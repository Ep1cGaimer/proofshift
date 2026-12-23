"""A function's way through the night, with recorded answers in place of a model."""

import json
from pathlib import Path

import pytest
from conftest import RECORDINGS, ROOT

from nightlemma import cli
from nightlemma.job import Job
from nightlemma.proposer import Replay
from nightlemma.result import combine, report

PLANTED = ROOT / "bench" / "ab" / "planted"


def drive(job, proposer):
    job.scout()
    while job.stage != "done":
        job.propose(proposer)
        if job.stage != "done":
            job.judge()
    return job


@pytest.mark.parametrize("target", ["latency_summary", "selectedBounds"])
def test_recorded_answers_end_in_a_proof(project, tmp_path, target):
    job = drive(Job(project, tmp_path, target, every_front=False), Replay(RECORDINGS))
    assert job.state["outcome"] == "proven", job.state
    final = combine(project, tmp_path)
    assert final["kept"] == [target]
    assert final["all_pass"]
    text = report(project, tmp_path)
    assert "Lean kernel and nanoda agree" in text
    assert "came from: replay" in text
    assert "SonarQube: not run" in text
    assert target in (tmp_path / "night.patch").read_text()


def test_a_wrong_rewrite_passes_the_tests_but_gets_no_proof(project, tmp_path):
    wrong = (PLANTED / "match_roads.py").read_text()
    without = Job(project, tmp_path / "a", "match_roads", proof=False, every_front=False)
    without.scout()
    assert without.submit("rewrite", wrong)["ok"]
    assert without.state["outcome"] == "accepted without proof"

    gated = Job(project, tmp_path / "b", "match_roads", proofs=1, every_front=False)
    gated.scout()
    assert gated.submit("rewrite", wrong)["ok"]
    assert gated.stage == "prove"
    assert "Prog.Statement" in gated.prompt()
    entry = gated.submit("proof", "theorem main : Prog.Statement := by\n  intro F _ E pieces roads radius\n  simp [New.match_roads, Old.match_roads]")
    assert not entry["ok"]
    assert gated.state["outcome"] == "not proven"
    assert combine(project, tmp_path / "b")["kept"] == []


def test_a_failing_rewrite_gets_useful_feedback(project, tmp_path):
    job = Job(project, tmp_path, "latency_summary", rewrites=2)
    job.scout()
    head = "def latency_summary(durations: list[float]) -> tuple[float, float]:\n"
    entry = job.submit("rewrite", head + "    return (0.0, 0.0)\n")
    assert entry["stage"] == "tests"
    assert "refused at the tests check" in job.prompt()
    with pytest.raises(ValueError, match="nothing to prove"):
        job.submit("proof", "x")
    assert job.submit("rewrite", project.original("latency_summary"))["stage"] == "timing"
    assert job.state["outcome"] == "no faster rewrite"
    with pytest.raises(ValueError, match="nothing can be submitted"):
        job.submit("rewrite", "x")


def test_the_statement_belongs_to_the_accepted_rewrite(project, tmp_path):
    """A later rewrite that is refused must not change what has to be proven."""
    job = Job(project, tmp_path, "latency_summary", every_front=False)
    job.scout()
    good = next((RECORDINGS / "latency_summary").glob("01-*")).read_text()
    assert job.submit("rewrite", good)["ok"]
    before = job.statement()
    assert not job.submit("rewrite", "def latency_summary(durations: list[float]) -> tuple[float, float]:\n    return (0.0, 0.0)\n")["ok"]
    assert job.statement() == before
    (job.lean_folder(1) / "Stmt.olean").unlink()
    fresh = Job(project, tmp_path, "latency_summary")
    assert fresh.statement() == before


def test_an_unsupported_function_is_left_alone(small, tmp_path):
    project = small("def f(n: int) -> int:\n    try:\n        return n\n    finally:\n        n = 0\n", cases="[[1]]", bench="[[1]]")
    job = Job(project, tmp_path, "f")
    assert job.scout()["outcome"] == "not supported"


@pytest.mark.parametrize("pending_left", [False, True])
def test_judge_reloads_a_saved_verdict(project, tmp_path, monkeypatch, pending_left):
    job = Job(project, tmp_path, "latency_summary")
    job.state["stage"] = "rewrite"
    job.save()
    stale = Job(project, tmp_path, "latency_summary")
    pending = {"number": 1, "kind": "rewrite", "text": "unused", "by": "test", "seconds": 0}
    (job.folder / "pending.json").write_text(json.dumps(pending))
    monkeypatch.setattr(job, "judge_rewrite", lambda *args: {"ok": False, "stage": "tests", "message": "refused"})
    entry = job.judge()
    if pending_left:
        (job.folder / "pending.json").write_text(json.dumps(pending))
    monkeypatch.setattr(stale, "submit", lambda *args, **kwargs: pytest.fail("judged twice"))
    assert stale.judge() == entry
    assert stale.state == job.state
    assert len(stale.state["attempts"]) == 1
    assert not (job.folder / "pending.json").exists()


def test_the_command_line(tmp_path, capsys, monkeypatch):
    monkeypatch.setattr("nightlemma.result.sonar_check", lambda root: {"ran": False, "message": "no gate was read: project is private (HTTP 403)"})
    def call(*args):
        code = cli.main([str(a) for a in args])
        return code, capsys.readouterr().out

    run = tmp_path / "run"
    assert len(json.loads(call("targets", run)[1])) == 11
    call("start", run, "--proposer", f"replay:{RECORDINGS}", "--allow-trades", "--targets", "latency_summary")
    assert json.loads(call("scout", run, "latency_summary")[1])["stage"] == "rewrite"
    assert "latency_summary" in call("prompt", run, "latency_summary")[1]
    for _ in range(2):
        call("propose", run, "latency_summary")
        call("judge", run, "latency_summary")
    assert json.loads(call("status", run)[1])[0]["outcome"] == "proven"
    assert json.loads(call("judge", run, "latency_summary")[1])["stage"] == "done"
    assert json.loads(call("finish", run)[1])["all_pass"]
    assert "no gate was read" in (run / "REPORT.md").read_text()
    assert "must not be merged yet" in (run / "REPORT.md").read_text()
    file = tmp_path / "x.py"
    file.write_text("x")
    assert call("submit", run, "latency_summary", "rewrite", file)[0] == 2
    assert Path(run / "run.json").exists()
