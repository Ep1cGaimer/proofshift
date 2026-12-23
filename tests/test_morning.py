"""Whole-night reports and live logs, using only recorded evidence."""

import json
import subprocess
import sys
import time
from datetime import datetime

import pytest
from conftest import RECORDINGS, ROOT

from nightlemma import cli
from nightlemma.job import Job
from nightlemma.proposer import Replay
from nightlemma.result import combine


def put(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value))


def journal(run, records, name="night.jsonl"):
    (run / name).write_text("".join(json.dumps(e) + "\n" for e in records))


def event(at, name, **details):
    return {"at": f"2026-01-01T{at}Z", "event": name, **details}


def report(run):
    assert cli.main(["--project", str(run / "not-a-project"), "morning", str(run)]) == 0
    return (run / "MORNING.md").read_text()


def pass_files(run, n, target, *, speed=None, attempts=None, outcome="proven"):
    folder = run / f"pass-{n:03}"
    attempts = attempts if attempts is not None else [
        {"kind": "rewrite", "number": 1, "ok": True, "timing": {"speedup": speed}},
        {"kind": "proof", "number": 2, "ok": True, "second_kernel": True},
    ]
    put(folder / "run.json", {"targets": [target], "proof_gate": True})
    put(folder / "functions" / target / "state.json", {
        "outcome": outcome, "stage": "done", "rewrite": 1, "attempts": attempts,
        "why": "model | unavailable\ntry later" if outcome == "stopped" else "",
    })
    put(folder / "final.json", {"kept": [target] if outcome == "proven" else [], "all_pass": True})
    (folder / "REPORT.md").write_text("finished")
    return folder


def test_whole_night_totals_patch_and_escaped_text(tmp_path):
    old = tmp_path / "original"
    old.mkdir()
    (old / "code.py").write_text("value = 1\n")
    first = pass_files(tmp_path, 1, "fast", speed=2)
    last = pass_files(tmp_path, 2, "fast", speed=3)
    for folder, value in ((first, 2), (last, 3)):
        final = folder / ".work" / "final"
        final.mkdir(parents=True)
        (final / "code.py").write_text(f"value = {value}\n")
        put(folder / "sonar.json", {"ran": True, "status": "OK", "message": "gate | OK\nlast analysis"})
    refused = [{"kind": "rewrite", "ok": False, "stage": "tests", "message": "bad | result\nnext line"}] * 2
    refused += [{"kind": "proof", "ok": False, "stage": "proof", "message": "open goals"}]
    for folder in (first, last):
        cfg = json.loads((folder / "run.json").read_text())
        cfg["targets"] += ["slow", "silent"]
        put(folder / "run.json", cfg)
        put(folder / "functions/slow/state.json", {"outcome": "not proven", "stage": "done", "attempts": refused})
        put(folder / "functions/silent/state.json", {"outcome": "stopped", "stage": "done", "attempts": [], "why": "model | unavailable\ntry later"})
    records = [event("00:00:00", "night started"),
               event("00:00:01", "pass started", **{"pass": 1}, project=str(old)),
               event("00:01:00", "pass finished", **{"pass": 1}, folder="pass-001", kept=["fast"]),
               event("00:01:01", "waiting", why="quota | empty\nagain", until="2026-01-01T00:02:00Z"),
               event("00:02:00", "night resumed"),
               event("00:02:01", "pass started", **{"pass": 2}, project=str(first / ".work/final")),
               event("00:02:02", "pass failed", **{"pass": 2}, why="exit 1"),
               event("00:02:03", "pass started", **{"pass": 2}, attempt=2),
               event("00:03:00", "pass finished", **{"pass": 2}, folder="pass-002", kept=["fast"]),
               event("00:03:01", "night finished")]
    journal(tmp_path, records)
    text = report(tmp_path)
    assert "1 function" in text.split("##")[0]
    assert "0 h 3 min" in text.split("##")[0]
    assert "Model answers: 10" in text.split("##")[0]
    assert "SonarQube" in text.split("##")[0] and "OK" in text.split("##")[0]
    for heading in ("Needs you", "Faster now", "Tried and refused", "What went wrong", "Timeline"):
        assert f"## {heading}" in text
    assert "2x" in text and "3x" in text and "6x" not in text
    assert "proven" in text and "pass-001" in text and "pass-002" in text
    assert "| slow | 4 | 2 |" in text
    assert "different results" in text
    assert "silent" in text and "never got an answer" in text
    assert "quota \\| empty<br>again" in text
    assert "model \\| unavailable<br>try later" in text
    for at in ("00:01:01", "00:02:00", "00:02:02", "00:02:03"):
        assert at in text
    assert "UTC" in text
    patch = (tmp_path / "night.patch").read_text()
    assert "-value = 1" in patch and "+value = 3" in patch
    assert "value = 2" not in patch


@pytest.mark.parametrize("gate", [None, {"ran": False, "message": "no token"}, {"ran": True, "status": "ERROR", "message": "failed"}])
def test_missing_evidence_and_failed_gate_are_not_permission_to_merge(tmp_path, gate):
    folder = pass_files(tmp_path, 1, "f", speed=None)
    if gate is not None:
        put(folder / "sonar.json", gate)
    journal(tmp_path, [event("00:00:00", "pass started", **{"pass": 1}),
                       event("00:00:10", "pass finished", **{"pass": 1}, kept=["f"])])
    text = report(tmp_path)
    assert "missing" in text.lower()
    assert "read and merge" not in text.lower()
    assert "not" in text.split("##")[0].lower() or "unknown" in text.split("##")[0].lower()
    assert (tmp_path / "night.patch").read_text() == ""


def test_duration_waits_and_only_unplanned_problems(tmp_path):
    journal(tmp_path, [
        {"at": "2026-01-01T01:00:00+01:00", "event": "night started"},
        event("00:01:00", "waiting", why="pace", until="2026-01-01T05:00:00Z"),
        event("01:03:00", "pass started", **{"pass": 1}),
        event("01:04:00", "waiting", why="model unavailable"),
        event("03:05:00", "night resumed"),
        event("03:06:00", "pass failed", **{"pass": 1}, why="Killed"),
        event("03:07:00", "pass started", **{"pass": 1}, attempt=2),
        event("03:08:00", "morning failed", why="exit 7"),
        event("06:03:00", "waiting", why="pace"),
    ])
    text = report(tmp_path)
    summary = text.split("##")[0]
    assert "6 h 3 min" in summary
    assert "2026-01-01T00:00:00Z" in summary
    assert "2026-01-01T06:03:00Z" in summary
    assert "UTC" in summary
    assert "Waiting: planned pauses 1 h 2 min; waits for the model 2 h 1 min" in summary
    problems = text.split("## What went wrong")[1].split("## Timeline")[0]
    assert "pace" not in problems
    for detail in ("model unavailable", "night resumed", "Killed", "retrying checkpoints", "morning failed"):
        assert detail in problems


def test_unfinished_pass_and_partial_journal(tmp_path):
    folder = pass_files(tmp_path, 1, "f", speed=2)
    (folder / "final.json").unlink()
    journal(tmp_path, [event("00:00:00", "pass started", **{"pass": 1})])
    with (tmp_path / "night.jsonl").open("a") as out:
        out.write('{"at":')
    text = report(tmp_path)
    assert "missing" in text.lower() and "unfinished" in text.lower()
    assert "0 functions" in text.split("##")[0]


def test_real_replayed_pass(project, tmp_path):
    folder = tmp_path / "pass-001"
    put(folder / "run.json", {"targets": ["latency_summary"], "proof_gate": True})
    job = Job(project, folder, "latency_summary", every_front=False)
    job.scout()
    while job.stage != "done":
        job.propose(Replay(RECORDINGS))
        if job.stage != "done":
            job.judge()
    assert job.state["outcome"] == "proven"
    combine(project, folder)
    (folder / "REPORT.md").write_text("finished")
    journal(tmp_path, [event("00:00:00", "pass started", **{"pass": 1}, project=str(project.root)),
                       event("00:01:00", "pass finished", **{"pass": 1}, kept=["latency_summary"])])
    text = report(tmp_path)
    assert "1 function" in text and "latency_summary" in text and "proven" in text
    assert "Nothing went wrong" in text
    assert (tmp_path / "night.patch").read_text() == (folder / "night.patch").read_text()


def test_scheduler_writes_morning_before_waiting(tmp_path):
    process = subprocess.Popen(
        ["node", "crew/all-night.mjs", str(tmp_path), "--hours", "0.01",
         "--wait-for-model", "1", "--targets", "latency_summary",
         "--proposer", f"replay:{tmp_path / 'empty'}", "--python", sys.executable],
        cwd=ROOT, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
    )
    try:
        deadline = time.monotonic() + 30
        while True:
            path = tmp_path / "night.jsonl"
            records = [json.loads(line) for line in path.read_text().splitlines()] if path.exists() else []
            if any(e["event"] == "waiting" for e in records):
                break
            assert time.monotonic() < deadline
            assert process.poll() is None
            time.sleep(0.05)
        assert "latency_summary" in (tmp_path / "MORNING.md").read_text()
        assert (tmp_path / "night.patch").exists()
    finally:
        process.terminate()
        process.communicate(timeout=10)


def test_scheduler_logs_morning_failure_and_keeps_going(tmp_path):
    wrapper = tmp_path / "python"
    wrapper.write_text(
        f"#!{sys.executable}\nimport os, sys\n"
        "if 'morning' in sys.argv:\n    sys.exit(7)\n"
        f"os.execv({sys.executable!r}, [{sys.executable!r}, *sys.argv[1:]])\n"
    )
    wrapper.chmod(0o755)
    result = subprocess.run(
        ["node", "crew/all-night.mjs", str(tmp_path), "--hours", "0.01",
         "--targets", "latency_summary", "--proposer", f"replay:{tmp_path / 'empty'}",
         "--python", str(wrapper)], cwd=ROOT, capture_output=True, text=True, timeout=60,
    )
    assert result.returncode == 1  # No answers, not the morning command's exit 7.
    records = [json.loads(line) for line in (tmp_path / "night.jsonl").read_text().splitlines()]
    assert sum(e["event"] == "morning failed" for e in records) == 2
    assert any(e["event"] == "night finished" for e in records)
    assert any(e["event"] == "pass finished" for e in records)


def test_unproven_changes_are_not_called_proven(tmp_path):
    folder = pass_files(tmp_path, 1, "unsafe", speed=2, outcome="accepted without proof")
    put(folder / "final.json", {"kept": ["unsafe"], "all_pass": True})
    journal(tmp_path, [event("00:00:00", "pass started", **{"pass": 1})])
    text = report(tmp_path)
    assert "0 functions" in text.split("##")[0]
    assert "NOT proven" in text and "do not merge without proof" in text


def watch(run, *options):
    return subprocess.run(["node", "crew/watch.mjs", str(run), *options], cwd=ROOT,
                          capture_output=True, text=True, timeout=10)


def test_watch_once_single_and_all_night(tmp_path):
    inner = tmp_path / "pass-001"
    inner.mkdir()
    events = [event("16:03:00", "started", target="latency_summary"),
              {"at": "2026-01-01T16:03:12Z", "target": "latency_summary", "step": "judge", "ms": 12000, "ok": True, "stage": "prove"},
              event("16:03:13", "resumed", target="latency_summary", next=["propose"])]
    journal(inner, events, "events.jsonl")
    journal(tmp_path, [event("16:02:59", "pass started", **{"pass": 1}),
                       event("16:03:14", "waiting", why="no answers", until="2026-01-01T16:04:00Z")])
    for folder in (inner, tmp_path):
        result = watch(folder, "--once")
        assert result.returncode == 0, result.stderr
        assert f"{'latency_summary':18}  {'judge':8}  {'12.0 s':>8}  passed: now it needs a proof" in result.stdout
        started = next(line for line in result.stdout.splitlines() if line.endswith("  started"))
        assert started[10:] == f"{'latency_summary':18}  {'':8}  {'':8}  started"
        assert "—" not in result.stdout
        assert "resumed" in result.stdout and "propose" in result.stdout
        assert "\x1b" not in result.stdout
        local = datetime.fromisoformat(events[1]["at"]).astimezone().strftime("%H:%M:%S")
        assert local in result.stdout
    assert "waiting" in result.stdout


def test_watch_keeps_killed_gaps_without_inventing_results(tmp_path):
    journal(tmp_path, [
        event("00:00:00", "pass started", **{"pass": 1}),
        event("02:00:00", "pass failed", **{"pass": 1}, why="Killed"),
    ])
    with (tmp_path / "night.jsonl").open("a") as out:
        out.write('{"at":"2026-01-01T02:00:01Z","event":')
    result = watch(tmp_path, "--once")
    assert result.returncode == 0, result.stderr
    lines = result.stdout.splitlines()
    assert len(lines) == 2
    assert lines[0][10:] == f"{'pass-001':18}  {'':8}  {'':8}  pass started"
    assert lines[1][10:] == f"{'pass-001':18}  {'':8}  {'':8}  pass failed: Killed"


def test_watch_follows_new_passes_and_partial_lines(tmp_path):
    journal(tmp_path, [event("00:00:00", "night started")])
    process = subprocess.Popen(["node", "crew/watch.mjs", str(tmp_path)], cwd=ROOT,
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    try:
        time.sleep(0.3)
        folder = tmp_path / "pass-001"
        folder.mkdir()
        path = folder / "events.jsonl"
        path.write_text('{"at":"2026-01-01T00:00:01Z",')
        time.sleep(0.3)
        with path.open("a") as out:
            out.write('"target":"new_function","event":"resumed","next":["judge"]}\n')
        time.sleep(0.6)
        process.terminate()
        out, err = process.communicate(timeout=5)
        assert "new_function" in out and "judge" in out, err
        assert out.count("resumed") == 1
        assert out.count("night started") == 1
    finally:
        if process.poll() is None:
            process.kill()
            process.communicate()
