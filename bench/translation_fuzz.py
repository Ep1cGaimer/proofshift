"""A harder test of the translation: real code against the shared form on the judge's odd inputs.

Runs over the 11 original functions and every proven rewrite of the A/B test. Lean's own evaluation
is compared on a few of the same inputs. Prints one JSON line for each program.

    python bench/translation_fuzz.py [BATCH...]
"""

from __future__ import annotations

import json
import random
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "src"), str(ROOT / "bench" / "ab")]

import heavy_cases  # noqa: E402

from nightlemma.conformance import compare, lean_check  # noqa: E402
from nightlemma.gate import write_statement  # noqa: E402
from nightlemma.lean import emit  # noqa: E402
from nightlemma.project import Project, Runner  # noqa: E402

CASES = 150
IN_LEAN = 12


def main() -> int:
    project = Project(ROOT / "testbed" / "pathfinder")
    programs = [("original", t, None) for t in project.targets] if "original" in sys.argv or len(sys.argv) == 1 else []
    for batch in sys.argv[1:] or ["careful-1", "careful-2", "plain-1", "plain-2"]:
        for file in sorted((ROOT / "runs" / "ab" / batch / "proof" / "functions").glob("*/state.json")):
            state = json.loads(file.read_text())
            if state["outcome"] == "proven":
                programs.append((batch, state["target"], (file.parent / state["attempts"][state["rewrite"] - 1]["file"]).read_text()))
    bad = 0
    for name, target, rewrite in programs:
        with tempfile.TemporaryDirectory() as folder, Runner(project, target, Path(folder)) as runner:
            text = project.splice(target, rewrite) if rewrite else None
            module = project.translate(target, text)
            runner.load("new", text)
            params = next(f for f in runner.module["fns"] if f["name"] == target)["params"]
            rng = random.Random(f"fuzz {target}")
            cases = [runner.encode(heavy_cases.draw(rng, n % 2 == 1, runner.structs, params)) for n in range(CASES)]
            problems, runs, texts = compare(runner, "new", module, cases)
            write_statement(Path(folder), emit(runner.module, module))
            lean = lean_check(runner, module, "New", cases[-IN_LEAN:], runs[-IN_LEAN:], texts[-IN_LEAN:], Path(folder))
        bad += len(problems) + len(lean)
        print(json.dumps({"program": name, "target": target, "inputs": CASES, "different": len(problems), "in_lean": IN_LEAN, "lean_different": len(lean), "first": (problems + lean)[:1]}), flush=True)
    return bad > 0


if __name__ == "__main__":
    sys.exit(main())
