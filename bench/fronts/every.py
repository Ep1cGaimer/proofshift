"""Every change that was kept with a proof, through the check on every front. See PLAN.md.

    every.py OUT.json [part of a name]
"""

from __future__ import annotations

import json
import os
import sys
import tempfile
from collections.abc import Iterator
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(ROOT / "src"), str(ROOT / "bench" / "big")]

from big_ab import open_repo  # noqa: E402

from nightlemma import checks, fronts  # noqa: E402
from nightlemma.project import Project  # noqa: E402

RUNS = ROOT / "runs"


def changes() -> Iterator[tuple[str, Any, str, str]]:
    """(name, project, target, the rewrite) of every change that is kept with a proof."""
    small = Project(ROOT / "testbed" / "pathfinder")
    folders = [(f"pathfinder {n}", small, RUNS / "ab" / n / "proof" / "functions") for n in ("careful-1", "careful-2", "plain-1", "plain-2")]
    folders += [(which, open_repo(which, "proof"), RUNS / "big" / which / "proof" / "functions") for which in ("sympy", "pytorch")]
    for name, project, folder in folders:
        for file in sorted(folder.glob("*/state.json")):
            state = json.loads(file.read_text())
            if state["outcome"] == "proven":
                yield f"{name}/{file.parent.name}", project, file.parent.name, (file.parent / state["attempts"][state["rewrite"] - 1]["file"]).read_text()


def one(project: Any, target: str, rewrite: str) -> dict[str, Any]:
    hands_off = checks.readers(project, target)
    text = project.splice(target, rewrite)
    with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR")) as work:
        with project.runner(target, Path(work)) as runner:
            runner.load("new", text)
            overall = checks.timing(runner, [runner.encode(c) for c in project.cases().bench(target)], 1 + fronts.TOLERANCE)
        found = fronts.check(project, target, Path(work), text, rewrite)
    return {**found.as_dict(), "kept": hands_off.ok and overall.ok and found.ok, "read by something": not hands_off.ok, "overall": overall.data, "faster overall": overall.ok, "message": found.message()}


def main(out: Path, part: str = "") -> None:
    found = json.loads(out.read_text()) if out.exists() else {}
    for name, project, target, rewrite in changes():
        if name in found or part not in name:
            continue
        found[name] = one(project, target, rewrite)
        row = found[name]
        print(name, "KEPT" if row["kept"] else "refused", {k: row[k] for k in ("read by something", "faster overall", "slower", "hungrier", "tested", "lasting")}, flush=True)
        out.write_text(json.dumps(found, indent=1) + "\n")


if __name__ == "__main__":
    main(Path(sys.argv[1]), *sys.argv[2:])
