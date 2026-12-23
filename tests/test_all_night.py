"""Exercise the overnight scheduler with real checkpoints and replayed answers."""

import json
import os
import signal
import subprocess
import sys
import time
from datetime import datetime, timezone

from conftest import ROOT


def entries(run):
    path = run / "night.jsonl"
    return [json.loads(line) for line in path.read_text().splitlines()] if path.exists() else []


def start(run, *options):
    return subprocess.Popen(
        ["node", "crew/all-night.mjs", str(run), "--targets", "latency_summary",
         "--proposer", f"replay:{run / 'empty'}", "--python", sys.executable, *options],
        cwd=ROOT, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, start_new_session=True,
    )


def finish(process, timeout=120):
    _, errors = process.communicate(timeout=timeout)
    assert process.returncode == 0, errors.decode()[-1200:]


def stop(process):
    if process.poll() is None:
        os.killpg(process.pid, signal.SIGKILL)
    process.communicate()


def wait_for(run, event, count=1):
    deadline = time.monotonic() + 180
    while sum(e["event"] == event for e in entries(run)) < count:
        assert time.monotonic() < deadline
        time.sleep(0.02)


def milliseconds(at):
    elapsed = datetime.fromisoformat(at.replace("Z", "+00:00")) - datetime(1970, 1, 1, tzinfo=timezone.utc)
    return (elapsed.days * 86400 + elapsed.seconds) * 1000 + elapsed.microseconds // 1000


def test_no_answers_waits_and_continues_with_pace(tmp_path):
    hours = 0.1
    # Longer than a pass takes to exit, even with coverage on. A wait that is already over is not logged.
    process = start(tmp_path, "--hours", str(hours), "--wait-for-model", "0.1", "--pace", "0.4")
    try:
        wait_for(tmp_path, "pass finished", count=2)
        wait_for(tmp_path, "waiting", count=3)
    finally:
        stop(process)
    # Finish through the real deadline path without waiting out the roomy night.
    finish(start(tmp_path, "--hours", "0.000001", "--wait-for-model", "0.002"))
    log = entries(tmp_path)
    assert log[0]["event"] == "night started"
    assert log[-1]["event"] == "night finished"
    starts = [e for e in log if e["event"] == "pass started"]
    assert len(starts) >= 2
    assert len({e["project"] for e in starts}) == 1
    finished = [e for e in log if e["event"] == "pass finished"]
    assert all(milliseconds(b["at"]) - milliseconds(a["at"]) >= 6000 for a, b in zip(finished, starts[1:]))
    assert all(milliseconds(b["at"]) - milliseconds(a["at"]) >= 23900 for a, b in zip(starts, starts[1:]))
    assert all(milliseconds(e["at"]) < milliseconds(log[0]["at"]) + hours * 3_600_000 for e in starts)
    for e in log:
        milliseconds(e["at"])
        if e["event"] == "waiting":
            assert e["why"]
            assert milliseconds(e["until"]) <= milliseconds(log[0]["at"]) + hours * 3_600_000
        if e["event"] == "pass finished":
            assert e["kept"] == []
            assert e["stopped"][0]["target"] == "latency_summary"
            assert e["stopped"][0]["why"]
            assert e["judged"] == 0
    events = [e["event"] for e in log]
    assert events[:4] == ["night started", "pass started", "pass finished", "waiting"]
    text = (tmp_path / "ALL_NIGHT.md").read_text()
    assert "| Started | Finished |" in text
    assert "stopped" in text.lower() and "no answers came" in text


def test_kill_during_wait_does_not_repeat_finished_pass(tmp_path):
    # Keep the requested wait longer than the whole night, so a resumed wait
    # must reach the deadline without launching another pass.
    options = ("--hours", "0.1", "--wait-for-model", "60")
    first = start(tmp_path, *options)
    try:
        wait_for(tmp_path, "waiting")
    finally:
        stop(first)
    before = entries(tmp_path)
    resumed = start(tmp_path, *options)
    try:
        wait_for(tmp_path, "waiting", count=2)
        assert len([e for e in entries(tmp_path) if e["event"] == "pass started"]) == 1
    finally:
        stop(resumed)
    finish(start(tmp_path, *options, "--hours", "0.000001"))
    log = entries(tmp_path)
    assert log[:len(before)] == before
    assert log[len(before)]["event"] == "night resumed"
    assert len([e for e in log if e["event"] == "pass started"]) == 1
    assert len([e for e in log if e["event"] == "pass finished"]) == 1
    assert not (tmp_path / "pass-002").exists()


def test_failed_pass_resumes_its_checkpoints(tmp_path):
    wrapper = tmp_path / "python"
    marker = tmp_path / "failed"
    wrapper.write_text(
        f"#!{sys.executable}\nimport os, sys\nfrom pathlib import Path\n"
        f"marker = Path({str(marker)!r})\n"
        "if 'propose' in sys.argv and not marker.exists():\n"
        "    marker.touch()\n    sys.exit(1)\n"
        f"os.execv({sys.executable!r}, [{sys.executable!r}, *sys.argv[1:]])\n"
    )
    wrapper.chmod(0o755)
    process = start(tmp_path, "--hours", "0.1", "--wait-for-model", "60", "--python", str(wrapper))
    try:
        wait_for(tmp_path, "pass finished")
    finally:
        stop(process)
    log = entries(tmp_path)
    events = [e["event"] for e in log]
    assert events[:6] == ["night started", "pass started", "pass failed", "waiting", "pass started", "pass finished"]
    assert [e["pass"] for e in log if e["event"] == "pass started"] == [1, 1]
    assert milliseconds(log[4]["at"]) - milliseconds(log[2]["at"]) >= 60000
    inner = [json.loads(line) for line in (tmp_path / "pass-001" / "events.jsonl").read_text().splitlines()]
    assert any(e.get("event") == "resumed" for e in inner)
    assert sum(e.get("step") == "scout" for e in inner) == 1


def test_expired_night_starts_nothing(tmp_path):
    (tmp_path / "started.txt").write_text("2000-01-01T00:00:00.000Z\n")
    finish(start(tmp_path, "--hours", "0.001", "--wait-for-model", "0.001"))
    assert not list(tmp_path.glob("pass-*"))
    assert [e["event"] for e in entries(tmp_path)] == ["night resumed", "night finished"]
