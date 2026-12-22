"""Runs the A/B test described in PLAN.md. The two arms share the first stage, so they see the same rewrites.

    ab.py setup BATCH STYLE      first stage: rewrites, judged by tests and timing
    ab.py fork BATCH             second arm: the same rewrites, plus the proof stage
    ab.py planted                the planted wrong rewrites, for the proof stage only
    ab.py desk RUN FOLDER T...   a folder with a `crew` command for whoever plays the model
    ab.py judge BATCH            the hidden judge, on every rewrite either arm accepted
"""

from __future__ import annotations

import json
import shutil
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(ROOT / "src"), str(HERE)]

from nightlemma import checks  # noqa: E402
from nightlemma.job import SUFFIX, Job, write_json  # noqa: E402
from nightlemma.project import Project, Runner  # noqa: E402

RUNS = ROOT / "runs" / "ab"
PROJECT = Project(ROOT / "testbed" / "pathfinder")

DESK = """#!/bin/sh
# list | prompt FUNCTION | submit FUNCTION FILE | stop FUNCTION "reason"
exec {python} {script} crew {run} "$@"
"""


def setup(batch: str, style: str) -> None:
    run = RUNS / batch / "tests"
    for target in PROJECT.targets:
        print(target, Job(PROJECT, run, target, proof=False, style=style, every_front=False).scout()["stage"], flush=True)


def enter_proof(job: Job, number: int) -> None:
    """Give an accepted rewrite its Lean statement, or send it back when it can't be modelled."""
    entry = job.state["attempts"][number - 1]
    text = (job.folder / entry["file"]).read_text()
    with Runner(PROJECT, job.target, job.work) as runner:
        check = checks.translation(runner, job.target, PROJECT.splice(job.target, text), job.golden(runner), job.lean_folder(number))
    job.state |= {"outcome": None}
    if check.ok:
        job.state |= {"stage": "prove", "rewrite": number}
    else:
        entry |= {"ok": False, "stage": check.stage, "message": check.message}
        job.state.pop("rewrite", None)
        job.state["stage"] = "rewrite"
        if job.left("rewrite") <= 0:
            job.finish("no faster rewrite", "the rewrite attempts ran out")
    job.save()


def fork(batch: str) -> None:
    for target in PROJECT.targets:
        source = RUNS / batch / "tests" / "functions" / target
        goal = RUNS / batch / "proof" / "functions" / target
        shutil.copytree(source, goal)
        state = json.loads((goal / "state.json").read_text())
        write_json(goal / "state.json", {**state, "proof_gate": True})
        job = Job(PROJECT, RUNS / batch / "proof", target)
        if state["outcome"] == "accepted without proof":
            enter_proof(job, state["rewrite"])
        print(target, job.state["stage"], job.state["outcome"], job.state["attempts"][-1]["message"][:100] if job.state["attempts"] else "", flush=True)


def planted() -> None:
    """Skips the timing check: some planted rewrites are not faster, and here only the proof stage is tested."""
    run = RUNS / "planted" / "proof"
    funnel = {}
    for file in sorted((HERE / "planted").iterdir()):
        target, text = file.stem, file.read_text()
        job = Job(PROJECT, run, target, every_front=False)
        with Runner(PROJECT, target, job.work) as runner:
            new = PROJECT.splice(target, text)
            tests = checks.tests(runner, new, job.golden(runner))
            timing = checks.timing(runner, job.bench(runner)) if tests.ok else None
        funnel[target] = {"tests": tests.ok, "timing": timing.ok if timing else None, "speedup": timing.data["speedup"] if timing else None}
        if not tests.ok:
            job.finish("stopped by the tests", tests.message[:200])
            continue
        name = f"01-rewrite{SUFFIX[job.language]}"
        (job.folder / name).write_text(text)
        job.state |= {"stage": "rewrite", "attempts": [{"number": 1, "kind": "rewrite", "by": "planted", "file": name, "ok": True, "stage": "tests", "message": tests.message, "timing": None}]}
        enter_proof(job, 1)
        print(target, funnel[target], job.state["stage"], flush=True)
    write_json(RUNS / "planted" / "funnel.json", funnel)


def desk(run: Path, folder: Path, targets: list[str]) -> None:
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "crew").write_text(DESK.format(python=sys.executable, script=HERE / "ab.py", run=run.resolve()))
    (folder / "crew").chmod(0o755)
    (folder / "functions.txt").write_text("\n".join(targets) + "\n")


def crew(run: Path, command: str, *args: str) -> None:
    """What the model can do: read its prompt, hand in an answer, or stop."""
    jobs = {p.name: Job(PROJECT, run, p.name) for p in sorted((run / "functions").iterdir())}
    if command == "list":
        for job in jobs.values():
            print(f"{job.target}: {job.stage}, {job.left('rewrite')} rewrites and {job.left('proof') if job.state['proof_gate'] else 0} proofs left")
        return
    job = jobs[args[0]]
    if command == "prompt":
        print(job.prompt())
    elif command == "submit":
        kind = "proof" if args[1].endswith(".lean") else "rewrite"
        entry = job.submit(kind, Path(args[1]).read_text(), by="Claude subagent")
        print(("ACCEPTED" if entry["ok"] else "REFUSED") + f" at the {entry['stage']} check\n{entry['message']}")
        print(f"now: {job.stage}{', ' + job.state['outcome'] if job.state['outcome'] else ''}; {job.left(kind)} {kind} attempts left")
    elif command == "stop":
        job.finish("not proven" if job.stage == "prove" else "no faster rewrite", f"the model stopped: {args[1]}")


def judge(batch: str) -> None:
    from judge import judge as run_judge

    seen: dict[tuple[str, str], dict[str, object]] = {}
    answer: dict[str, dict[str, object]] = {}
    for arm in ("tests", "proof"):
        for file in sorted((RUNS / batch / arm / "functions").glob("*/state.json")) if (RUNS / batch / arm).exists() else []:
            job = Job(PROJECT, RUNS / batch / arm, file.parent.name)
            if not job.state.get("rewrite"):
                continue
            text = job.accepted()
            key = (job.target, text)
            if key not in seen:
                seen[key] = run_judge(PROJECT, job.target, text, job.work)
            answer[f"{arm}/{job.target}"] = {"outcome": job.state["outcome"], "attempt": job.state["rewrite"], **seen[key]}
            print(arm, job.target, job.state["outcome"], seen[key]["verdict"], flush=True)
    write_json(RUNS / batch / "judge.json", answer)


if __name__ == "__main__":
    command, *rest = sys.argv[1:]
    if command == "desk":
        desk(Path(rest[0]), Path(rest[1]), rest[2:])
    elif command == "crew":
        crew(Path(rest[0]), *rest[1:])
    else:
        {"setup": setup, "fork": fork, "planted": planted, "judge": judge}[command](*rest)
