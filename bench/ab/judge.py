"""The judge: a long run of the real old and new functions on inputs neither arm saw."""

from __future__ import annotations

import random
import sys
from pathlib import Path
from typing import Any

sys.path[:0] = [str(Path(__file__).resolve().parents[2] / "src"), str(Path(__file__).resolve().parent)]

import heavy_cases  # noqa: E402

from nightlemma.project import Project, Runner, WorkerError  # noqa: E402

ORDINARY = 4000
EXOTIC = 2000


def judge(project: Project, target: str, rewrite: str, work: Path, ordinary: int = ORDINARY, exotic: int = EXOTIC) -> dict[str, Any]:
    """"same", "wrong", or "wrong on exotic floats only", with the first input that shows it."""
    with Runner(project, target, work) as runner:
        runner.load("new", project.splice(target, rewrite))
        fn = next(f for f in runner.module["fns"] if f["name"] == target)
        realistic = [runner.encode(c) for c in project.cases().golden(target)]
        found = {}
        for kind, count in (("ordinary", ordinary), ("exotic", exotic)):
            rng = random.Random(f"judge {target} {kind}")
            cases = [runner.encode(heavy_cases.draw(rng, kind == "exotic", runner.structs, fn["params"])) for _ in range(count)]
            if kind == "ordinary":
                cases = realistic + cases
            bad, first, failures = 0, None, 0
            for at in range(0, len(cases), 200):
                part = cases[at : at + 200]
                try:
                    pairs = list(zip(part, runner.calls("old", part), runner.calls("new", part), strict=True))
                except WorkerError as error:
                    return {"verdict": "wrong", "first": str(error)}
                for case, old, new in pairs:
                    failures += "err" in old or "crash" in old
                    if old != new:
                        bad += 1
                        first = first or {"input": str(runner.decode_args(case))[:1500], "old": str(old)[:400], "new": str(new)[:400]}
            found[kind] = {"cases": len(cases), "different": bad, "original_fails": failures, "first": first}
    verdict = "wrong" if found["ordinary"]["different"] else "wrong on exotic floats only" if found["exotic"]["different"] else "same"
    return {"verdict": verdict, **found}
