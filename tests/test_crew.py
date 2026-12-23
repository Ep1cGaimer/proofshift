"""Kills the real Omega run in the middle, starts it again, and checks that finished work was kept."""

import json
import os
import shutil
import signal
import subprocess
import sys
import time

import pytest
from conftest import RECORDINGS, ROOT

pytestmark = pytest.mark.skipif(not (ROOT / "crew" / "node_modules").exists(), reason="run scripts/setup.sh first")


def start(run, python=sys.executable):
    command = ["node", "crew/night.mjs", str(run), "--proposer", f"replay:{RECORDINGS}:1.5", "--allow-trades", "--targets", "latency_summary,selectedBounds"]
    env = {**os.environ, "NIGHTLEMMA_PYTHON": str(python)}
    return subprocess.Popen(command, cwd=ROOT, env=env, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, start_new_session=True)


def events(run):
    file = run / "events.jsonl"
    return [json.loads(line) for line in file.read_text().splitlines()] if file.exists() else []


def test_a_killed_night_goes_on_where_it_stopped(tmp_path):
    first = start(tmp_path)
    deadline = time.monotonic() + 90
    # Wait until a rewrite was judged; the next model call is then on its way.
    while not any(e.get("step") == "judge" for e in events(tmp_path)):
        assert time.monotonic() < deadline
        time.sleep(0.05)
    third = start(tmp_path)
    assert third.wait(timeout=20) == 3, "a second crew must not enter the same run folder"
    os.killpg(first.pid, signal.SIGKILL)
    first.wait()
    before = events(tmp_path)
    assert not (tmp_path / "REPORT.md").exists()

    second = start(tmp_path)
    _, errors = second.communicate(timeout=120)
    assert second.returncode == 0, errors.decode()[-800:]
    after = events(tmp_path)[len(before) :]
    assert {e["target"] for e in after if e.get("event") == "resumed"}
    for target in ("latency_summary", "selectedBounds"):
        everything = [e for e in before + after if e.get("target") == target]
        assert sum(e.get("step") == "scout" for e in everything) == 1
        state = json.loads((tmp_path / "functions" / target / "state.json").read_text())
        assert state["outcome"] == "proven"
        assert [a["number"] for a in state["attempts"]] == list(range(1, len(state["attempts"]) + 1))
        judged = [e for e in everything if e.get("step") == "judge"]
        assert len(judged) == len(state["attempts"])
    assert "2 of 2 functions are faster" in (tmp_path / "REPORT.md").read_text()
    shutil.rmtree(tmp_path / ".work", ignore_errors=True)


def test_only_the_crew_is_killed_during_a_judge(tmp_path):
    wrapper = tmp_path / "python"
    wrapper.write_text(f"""#!{sys.executable}
import os
import runpy
import sys
import time
from pathlib import Path
from nightlemma.job import Job

root = Path({str(tmp_path)!r})
judge = Job.judge
submit = Job.submit

def entered(self):
    (root / f'judge-{{os.getpid()}}').touch()
    return judge(self)

def recorded(self, *args, **kwargs):
    call = f'{{self.target}} {{len(self.state["attempts"]) + 1}}'
    duplicate = (root / 'judged').exists() and call in (root / 'judged').read_text().splitlines()
    with (root / 'judged').open('a') as log:
        log.write(f'{{self.target}} {{len(self.state["attempts"]) + 1}}\\n')
    (root / 'checking').touch()
    while not (root / 'release').exists():
        time.sleep(0.05)
    if duplicate:
        deadline = time.monotonic() + 90
        while (self.folder / 'pending.json').exists():
            assert time.monotonic() < deadline
            time.sleep(0.05)
    return submit(self, *args, **kwargs)

Job.judge = entered
Job.submit = recorded
sys.argv = sys.argv[2:]
runpy.run_module('nightlemma.cli', run_name='__main__')
""")
    wrapper.chmod(0o755)

    def wait_for(predicate):
        deadline = time.monotonic() + 90
        while not predicate():
            assert time.monotonic() < deadline
            time.sleep(0.05)

    first = start(tmp_path, wrapper)
    second = None
    try:
        wait_for(lambda: (tmp_path / "checking").exists())
        entered = set(tmp_path.glob("judge-*"))
        first.kill()  # Only Node dies; its Python judge must remain alive.
        first.wait(timeout=10)
        second = start(tmp_path, wrapper)
        wait_for(lambda: bool(set(tmp_path.glob("judge-*")) - entered))
        (tmp_path / "release").touch()
        _, errors = second.communicate(timeout=180)
        assert second.returncode == 0, errors.decode()[-2000:]
        calls = (tmp_path / "judged").read_text().splitlines()
        for target in ("latency_summary", "selectedBounds"):
            state = json.loads((tmp_path / "functions" / target / "state.json").read_text())
            assert state["outcome"] == "proven"
            numbers = [a["number"] for a in state["attempts"]]
            assert numbers == list(range(1, len(numbers) + 1))
            assert [c for c in calls if c.startswith(target + " ")] == [f"{target} {n}" for n in numbers]
            assert sum(e.get("step") == "judge" and e.get("target") == target for e in events(tmp_path)) == len(numbers)
    finally:
        (tmp_path / "release").touch()
        for process in (first, second):
            if process is not None:
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                process.wait()


def all_night(run, *options):
    command = ["node", "crew/all-night.mjs", str(run), "--targets", "latency_summary", "--python", sys.executable, *options]
    return subprocess.run(command, cwd=ROOT, capture_output=True, text=True, timeout=120, check=False)


def test_all_night_chains_its_passes(tmp_path):
    """The recording fits the first pass only, so the second one stops, starting from the proven code."""
    result = all_night(tmp_path, "--hours", "1", "--allow-trades", "--proposer", f"replay:{RECORDINGS}")
    assert result.returncode == 1
    text = (tmp_path / "ALL_NIGHT.md").read_text()
    assert "| 1 | `latency_summary` |" in text
    assert "| 2 | nothing |" in text
    first = (RECORDINGS / "latency_summary" / "01-rewrite.py").read_text().strip().splitlines()[-1]
    assert first in (tmp_path / "pass-001" / ".work" / "final" / "backend" / "routing.py").read_text()


def test_all_night_stops_when_no_model_answers(tmp_path):
    result = all_night(tmp_path, "--hours", "1", "--proposer", f"replay:{tmp_path / 'nothing'}")
    assert result.returncode == 1
    assert "no answers came" in (tmp_path / "ALL_NIGHT.md").read_text()
