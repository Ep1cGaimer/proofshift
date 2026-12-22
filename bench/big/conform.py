"""Real code, the shared form and Lean on real inputs, for every readable function of a repo.

    conform.py REPO READABLE.json OUT.json [WORKERS]
"""

from __future__ import annotations

import json
import shutil
import sys
import tempfile
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from typing import Any

from setup import OPEN

from nightlemma.conformance import compare, lean_check
from nightlemma.gate import write_statement
from nightlemma.lean import emit
from nightlemma.repo import RepoRunner

LEAN = 10


def one(job: tuple[str, dict[str, Any]]) -> dict[str, Any]:
    which, row = job
    repo = OPEN[which]()
    name = row["name"]
    repo.add_target(f"{row['module']}:{name}")
    work = Path(tempfile.mkdtemp(prefix="conform-"))
    try:
        with RepoRunner(repo, name, work) as runner:
            cases = [runner.encode(c) for c in repo.cases().golden(name)]
            problems, runs, texts = compare(runner, "old", runner.module, cases)
            if not problems:
                write_statement(work, emit(runner.module, runner.module))
                step = max(1, len(cases) // LEAN)
                some = range(0, len(cases), step)
                problems = lean_check(runner, runner.module, "Old", [cases[i] for i in some], [runs[i] for i in some], [texts[i] for i in some], work)
        return {**row, "cases": len(cases), "errors": sum(t.startswith("E:") for t in texts), "problems": problems[:3]}
    except Exception as error:  # noqa: BLE001 - one bad function must not stop the count
        return {**row, "cases": 0, "problems": [f"{type(error).__name__}: {error}"[:600]]}
    finally:
        shutil.rmtree(work, ignore_errors=True)


def main(which: str, readable: Path, out: Path, workers: int = 4) -> None:
    rows = json.loads(readable.read_text())["readable"]
    with ProcessPoolExecutor(workers) as pool:
        done = list(pool.map(one, [(which, r) for r in rows]))
    good = [d for d in done if not d["problems"]]
    out.write_text(json.dumps(done, indent=1) + "\n")
    print(which, "functions", len(done), "agree", len(good), "on", sum(d["cases"] for d in good), "inputs")
    for d in done:
        if d["problems"]:
            print(d["module"], d["name"], str(d["problems"][0])[:300].replace("\n", " "))


if __name__ == "__main__":
    main(sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3]), int(sys.argv[4]) if len(sys.argv) > 4 else 4)
