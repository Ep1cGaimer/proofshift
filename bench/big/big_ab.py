"""The long run on a big repo, with the proof gate and without it. See PLAN.md.

    big_ab.py setup REPO                       time every chosen function; the first side's queue
    big_ab.py desk REPO SIDE FOLDER [T...]     a folder with a `crew` command for whoever plays the model
    big_ab.py fork REPO                        the second side: the same accepted rewrites, now to be proven
    big_ab.py again REPO                       kept changes whose proof no longer passes since the checker was corrected, to be proven once more
    big_ab.py judge REPO                       the hidden judge, on every change either side kept
    big_ab.py tree REPO                        write the second side's tree from the proven changes
"""

from __future__ import annotations

import ast
import json
import os
import re
import shutil
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(ROOT / "src"), str(HERE)]

from setup import HOME, OPEN, PYTHON  # noqa: E402

from nightlemma import checks  # noqa: E402
from nightlemma.job import Job, write_json  # noqa: E402
from nightlemma.repo import Repo  # noqa: E402

RUNS = Path(os.environ.get("BIG_RUNS", ROOT / "runs" / "big"))
REWRITES, PROOFS = 4, 12

DESK = """#!/bin/sh
# {help}
exec {python} {script} crew {repo} {side} "$@"
"""


def rows(which: str) -> list[dict[str, Any]]:
    return json.loads((RUNS / f"targets-{which}.json").read_text())


def tree(which: str, side: str) -> Path:
    return HOME / "trees" / f"{which}-{side}"


def open_repo(which: str, side: str) -> Repo:
    """`tests` works in its growing tree. `proof` proves against the code as it was, and tries tests in a spare copy."""
    repo = OPEN[which](tree(which, "tests" if side == "tests" else "start"))
    if side in ("proof", "again"):
        repo.test_tree = tree(which, "spare")
    else:
        repo.typed_by = OPEN[which](tree(which, "start"))
    for row in rows(which):
        repo.add_target(f"{row['module']}:{row['name']}")
        if repo.typed_by:
            repo.typed_by.add_target(f"{row['module']}:{row['name']}")
    return repo


def job(repo: Repo, which: str, side: str, target: str) -> Job:
    return Job(repo, RUNS / which / side, target, proof=side != "tests", rewrites=REWRITES, proofs=PROOFS, style="rewrite_plain", every_front=False)


def setup(which: str) -> None:
    repo = open_repo(which, "tests")
    for row in rows(which):
        state = job(repo, which, "tests", row["name"]).scout()
        print(row["name"], state["stage"], state.get("scout"), state.get("why", ""), flush=True)


def desk(which: str, side: str, folder: Path, targets: list[str]) -> None:
    folder.mkdir(parents=True, exist_ok=True)
    usage = "list | next | show FUNCTION | submit FUNCTION FILE | skip FUNCTION \"reason\"" if side == "tests" else "list | prompt FUNCTION | submit FUNCTION FILE | stop FUNCTION \"reason\""
    (folder / "crew").write_text(DESK.format(help=usage, python=sys.executable, script=HERE / "big_ab.py", repo=which, side=side))
    (folder / "crew").chmod(0o755)
    names = {"repo": {"sympy": "SymPy", "pytorch": "PyTorch"}[which], "count": len(rows(which)), "desk": folder.resolve(), "tries": REWRITES, "proofs": PROOFS, "tree": tree(which, "tests"), "python": f"PYTHONPATH={tree(which, 'tests')} {PYTHON}"}
    (folder / "task.md").write_text((HERE / "prompts" / ("rewriter.md" if side == "tests" else "prover.md")).read_text().format(**names) + ((HERE / "prompts" / "supported.md").read_text() if side != "tests" else "") + ((HERE / "prompts" / "again.md").read_text() if side == "again" else ""))
    if targets:
        (folder / "functions.txt").write_text("\n".join(targets) + "\n")


def show(repo: Repo, one: Job) -> str:
    target = one.target
    spec = repo.targets[target]
    ring = repo.ring(target)
    note = (
        f"\nMost calls have {ring} = ZZ, the ring of integers, where every coefficient is a Python int. Your version is used for those calls only; other domains keep the original.\n"
        if ring
        else ""
    )
    done = one.used("rewrite")
    return (
        f"{target} in {repo.root / spec['file']}\n"
        f"The original takes {one.state['scout']['ms']} ms on {len(repo.cases().bench(target))} real inputs taken from the repo's tests. {one.left('rewrite')} tries left.\n{note}\n"
        f"```python\n{repo.original(target)}\n```\n"
        + (f"\nYour last try was refused at the {one.state['attempts'][-1]['stage']} check:\n{one.state['attempts'][-1]['message'][:1500]}\n" if done and not one.state["attempts"][-1]["ok"] else "")
    )


def own_helpers(repo: Repo, which: str, target: str) -> set[str]:
    """Functions that earlier changes added to this file. Each change must stand on its own, because the other side may refuse them."""
    module = repo.targets[target]["module"]
    here, start = repo.module(module), OPEN[which](tree(which, "start")).module(module)
    assert here is not None and start is not None
    return set(here.functions) - set(start.functions)


def keep(repo: Repo, one: Job) -> None:
    """An accepted change goes into the growing tree, so everything after it builds on it."""
    path = repo.root / repo.targets[one.target]["file"]
    path.write_text(repo.splice(one.target, one.accepted()))


def crew(which: str, side: str, command: str, *args: str) -> None:
    repo = open_repo(which, side)
    names = [r["name"] for r in rows(which)]
    folder = RUNS / which / side / "functions"
    if command == "list" or command == "next":
        states = {n: json.loads((folder / n / "state.json").read_text()) for n in names if (folder / n / "state.json").exists()}
        if command == "next":
            waiting = [n for n, s in states.items() if s["stage"] == "rewrite"]
            print(show(repo, job(repo, which, side, waiting[0])) + f"\n{len(waiting)} functions left in the queue." if waiting else "The queue is empty. You are done.")
            return
        mine = Path("functions.txt").read_text().split() if Path("functions.txt").exists() else list(states)
        for n in mine:
            s = states.get(n)
            if s:
                used = {k: sum(a["kind"] == k for a in s["attempts"]) for k in ("rewrite", "proof")}
                print(f"{n}: {s['stage']}{', ' + s['outcome'] if s['outcome'] else ''}; {s['limits']['rewrite'] - used['rewrite']} rewrites" + (f", {s['limits']['proof'] - used['proof']} proofs left" if side != "tests" else " left"))
        return
    one = job(repo, which, side, args[0])
    if command == "show":
        print(show(repo, one))
    elif command == "prompt":
        print(one.prompt())
    elif command == "submit":
        text = Path(args[1]).read_text()
        kind = "proof" if args[1].endswith(".lean") else "rewrite"
        if side == "tests":
            borrowed = own_helpers(repo, which, args[0]) & set(re.findall(r"\w+", text))
            if borrowed:
                print(f"NOT COUNTED: {sorted(borrowed)[0]} came with one of your earlier changes. Bring your own copy under another name.")
                return
        entry = one.submit(kind, text, by="Claude subagent")
        if side == "tests" and one.state["outcome"] == "accepted without proof":
            keep(repo, one)
        print(("ACCEPTED" if entry["ok"] else "REFUSED") + f" at the {entry['stage']} check\n{entry['message']}")
        print(f"now: {one.stage}{', ' + one.state['outcome'] if one.state['outcome'] else ''}; {one.left(kind)} {kind} tries left")
    elif command in ("skip", "stop"):
        one.finish("not proven" if one.stage == "prove" else "no faster rewrite", f"the model stopped: {args[1]}")
        print("noted")


def fork(which: str) -> None:
    repo = open_repo(which, "proof")
    for row in rows(which):
        source, goal = (RUNS / which / side / "functions" / row["name"] for side in ("tests", "proof"))
        if goal.exists():
            continue
        shutil.copytree(source, goal)
        state = json.loads((goal / "state.json").read_text())
        write_json(goal / "state.json", {**state, "proof_gate": True})
        one = job(repo, which, "proof", row["name"])
        if state["outcome"] == "accepted without proof":
            enter_proof(repo, one, state["rewrite"])
        print(row["name"], one.state["stage"], one.state["outcome"], one.state["attempts"][-1]["message"][:160].replace("\n", " ") if one.state["attempts"] else "", flush=True)


def again(which: str) -> None:
    """The model of `xs[i] = v` was corrected after the run. The runs stay as they were. A change whose old proof fails the corrected
    statement gets a new folder on the side `again`: the same rewrite, the old proof with its new error, and a fresh set of proof tries."""
    repo = open_repo(which, "again")
    for row in rows(which):
        source, goal = (RUNS / which / side / "functions" / row["name"] for side in ("proof", "again"))
        state = json.loads((source / "state.json").read_text()) if source.exists() else {}
        if state.get("outcome") != "proven" or goal.exists():
            continue
        last = state["attempts"][-1]
        one = Job(repo, Path(os.environ.get("TMPDIR", "/tmp")) / "again" / which, row["name"], proof=True, rewrites=REWRITES, proofs=PROOFS, style="rewrite_plain", every_front=False)
        enter = {"file": "01-rewrite.py", "number": 1, "kind": "rewrite", "by": "as in the run", "ok": True, "stage": "translation", "message": "", "timing": state["attempts"][state["rewrite"] - 1]["timing"]}
        (one.folder / "01-rewrite.py").write_text((source / state["attempts"][state["rewrite"] - 1]["file"]).read_text())
        one.state |= {"stage": "prove", "outcome": None, "attempts": [enter], "rewrite": 1}
        one.save()
        verdict = one.submit("proof", (source / last["file"]).read_text(), by="the proof of the run")
        print(row["name"], "still proven" if verdict["ok"] else "to be proven again", flush=True)
        if not verdict["ok"]:
            shutil.copytree(one.folder, goal)


def enter_proof(repo: Repo, one: Job, number: int) -> None:
    entry = one.state["attempts"][number - 1]
    text = (one.folder / entry["file"]).read_text()
    with repo.runner(one.target, one.work) as runner:
        check = checks.translation(runner, one.target, repo.splice(one.target, text), one.golden(runner), one.lean_folder(number))
    one.state |= {"outcome": None}
    if check.ok:
        one.state |= {"stage": "prove", "rewrite": number}
    else:
        entry |= {"ok": False, "stage": check.stage, "message": check.message}
        one.state.pop("rewrite", None)
        one.state["stage"] = "rewrite"
        if one.left("rewrite") <= 0:
            one.finish("no faster rewrite", "the rewrite attempts ran out")
    one.save()


def write_tree(which: str) -> None:
    """The second side's tree: the start plus every proven change. Two changes may bring a helper of the same name, so the later one's is renamed."""
    repo = open_repo(which, "proof")
    files = {repo.targets[row["name"]]["file"] for row in rows(which)}
    for file in files:
        shutil.copyfile(tree(which, "start") / file, tree(which, "proof") / file)
    for number, row in enumerate(rows(which)):
        one = job(repo, which, "proof", row["name"])
        if one.state["outcome"] != "proven":
            continue
        path = tree(which, "proof") / repo.targets[one.target]["file"]
        now, text = path.read_text(), one.accepted()
        taken = {n.name for n in ast.parse(now).body if isinstance(n, ast.FunctionDef)}
        for helper in [n.name for n in ast.parse(text).body if isinstance(n, ast.FunctionDef) and n.name != one.target and n.name in taken]:
            text = re.sub(rf"\b{helper}\b", f"{helper}_{number}", text)
        path.write_text(repo.splice(one.target, text, now))
        print("wrote", one.target)


def look(job_: tuple[str, str, str]) -> dict[str, Any]:
    from judge_big import judge as verdict

    which, target, text = job_
    repo = OPEN[which](tree(which, "start"))
    for row in rows(which):
        repo.add_target(f"{row['module']}:{row['name']}")
    return verdict(repo, target, text, Path(os.environ.get("TMPDIR", "/tmp")) / "judge-work")


def judge(which: str) -> None:
    wanted: dict[str, tuple[dict[str, Any], tuple[str, str, str]]] = {}
    for side in ("tests", "proof"):
        for row in rows(which):
            file = RUNS / which / side / "functions" / row["name"] / "state.json"
            state = json.loads(file.read_text()) if file.exists() else {}
            if state.get("outcome") not in ("accepted without proof", "proven"):
                continue
            text = (file.parent / state["attempts"][state["rewrite"] - 1]["file"]).read_text()
            wanted[f"{side}/{row['name']}"] = (state, (which, row["name"], text))
    todo = sorted({j for _, j in wanted.values()})
    with ProcessPoolExecutor(int(os.environ.get("JUDGES", "2"))) as pool:
        seen = dict(zip(todo, pool.map(look, todo), strict=True))
    answer = {k: {"outcome": state["outcome"], "attempt": state["rewrite"], **seen[j]} for k, (state, j) in wanted.items()}
    write_json(RUNS / which / "judge.json", answer)
    for k, v in answer.items():
        print(k, v["verdict"], v.get("recorded", {}).get("cases"), v.get("fits", {}).get("cases"), v.get("unusual", {}).get("cases"))


if __name__ == "__main__":
    what, which_, *rest = sys.argv[1:]
    if not re.fullmatch(r"\w+", which_):
        sys.exit("unknown repo")
    if what == "desk":
        desk(which_, rest[0], Path(rest[1]), rest[2:])
    elif what == "crew":
        crew(which_, *rest)
    else:
        {"setup": setup, "fork": fork, "again": again, "judge": judge, "tree": write_tree}[what](which_)
