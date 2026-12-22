"""Chooses the functions for the long run, as a profiler would: the ones that took most time in the repo's own tests.

    choose.py REPO CONFORM.json OUT.json LIMIT [LEAST]

Time is calls in the tests times the middle time of one call on the recorded inputs. A function must agree with its Lean model on every
recorded input, have at least LEAST of them, and have some work in it: a loop, or a call to another function of the repo.
"""

from __future__ import annotations

import ast
import contextlib
import json
import statistics
import sys
import tempfile
from pathlib import Path

from setup import OPEN

from nightlemma.project import WorkerError


def main(which: str, conform: Path, out: Path, limit: int, least: int = 15) -> None:
    repo = OPEN[which]()
    rows = []
    for row in json.loads(conform.read_text()):
        if row["problems"] or row["cases"] < least:
            continue
        repo.add_target(f"{row['module']}:{row['name']}")
        node = repo.module(row["module"]).functions[row["name"]]
        if not (row["functions"] > 1 or any(isinstance(n, ast.For | ast.While | ast.comprehension) for n in ast.walk(node))):
            continue
        with repo.runner(row["name"], Path(tempfile.mkdtemp())) as runner:
            runner.load("new", None)
            cases = [runner.encode(c) for c in repo.cases().golden(row["name"])]
            singles = []
            for c in cases[:: max(1, len(cases) // 25)]:
                with contextlib.suppress(WorkerError):
                    singles.append(min(s[0] for s in runner.bench([c], 3, 0.2)))
        if not singles:
            continue
        middle = statistics.median(singles)
        rows.append({**{k: row[k] for k in ("module", "name", "loops", "lines", "functions", "calls", "cases")}, "call_us": round(middle / 1e3, 2), "total_s": round(row["calls"] * middle / 1e9, 2), "ring": repo.ring(row["name"]), "file": repo.targets[row["name"]]["file"]})
    rows.sort(key=lambda r: -r["total_s"])
    out.write_text(json.dumps(rows[:limit], indent=1) + "\n")
    print(len(rows), "could be chosen,", len(rows[:limit]), "are")
    for r in rows[:limit]:
        print(r["module"], r["name"], r["calls"], r["call_us"], r["total_s"])


if __name__ == "__main__":
    main(sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]) if len(sys.argv) > 5 else 15)
