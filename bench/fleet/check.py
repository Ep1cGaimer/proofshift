"""Checks the C++ and Java results from the outside.

1. The accepted rewrites against the originals, on random inputs with extreme numbers, in the real languages.
2. Wrong rewrites that were planted on purpose: do the tests stop them, does the proof of the right version get them
   through, and does Lean prove that their statement is false? A false statement can't have an accepted proof.

    python bench/fleet/check.py [OUT.json]
"""

from __future__ import annotations

import json
import random
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "src"), str(ROOT / "tests")]

from samples import value  # noqa: E402

from nightlemma import checks  # noqa: E402
from nightlemma.gate import judge, lean_env  # noqa: E402
from nightlemma.project import Project, Runner  # noqa: E402

HERE = Path(__file__).resolve().parent
INPUTS = 3000
# Lean has to be told what the operations on "no floats at all" are.
UNIT = """
instance : Flt Unit where
  lit _ := (); ofInt _ := (); add _ _ := (); sub _ _ := (); mul _ _ := (); div _ _ := (); neg _ := (); abs _ := ()
  lt _ _ := false; le _ _ := false; eq _ _ := false; intDiv _ _ := (); fn _ _ := (); fnR _ _ := .ok (); toInt _ _ := .ok 0
  round _ _ := (); fmt _ _ := ""; sum _ := (); sorted xs := xs
instance : DecidableEq Unit := fun _ _ => .isTrue rfl
deriving instance DecidableEq for Except
"""


def random_check(project: Project, target: str, work: Path) -> dict[str, Any]:
    rewrite = next((HERE / "answers" / target).glob("01-rewrite.*")).read_text()
    with Runner(project, target, work) as runner:
        runner.load("new", project.splice(target, rewrite))
        rng = random.Random(f"fleet {target}")
        # NaN in a C++ sort is undefined, and the compiler can't show that it happened.
        odd = target != "waits_at_ranks"
        cases = []
        for number in range(INPUTS):
            case = [value(rng, t, runner.structs, small=number % 2 == 0, odd=odd) for t in runner.types]
            if target in ("moving_load", "movingLoad"):  # a window of minus a billion gives a billion zeros, which only tests the memory
                case[1] = rng.choice([rng.randint(-6, 9), rng.randint(1, 4), rng.choice([-(2**31), 1 - 2**31, 2**31 - 2, 2**31 - 1])])
            cases.append(runner.encode(case))
        different = failed = skipped = 0
        for at in range(0, INPUTS, 200):
            part = cases[at : at + 200]
            for old, new in zip(runner.calls("old", part), runner.calls("new", part), strict=True):
                skipped += old == {"err": "ub"}
                failed += "err" in old
                different += old != new and old != {"err": "ub"}
    return {"inputs": INPUTS, "different": different, "original_fails": failed, "undefined_in_the_original": skipped}


def refuted(lean: Path, text: str) -> bool:
    file = lean / "Refute.lean"
    file.write_text(f"import Stmt\nopen NL Prog\nset_option maxRecDepth 100000\nnamespace Refute\n{UNIT}\n{text}\nend Refute\n#print axioms Refute.wrong\n")
    run = subprocess.run(["lean", file.name], cwd=lean, env=lean_env(lean), capture_output=True, text=True, timeout=300, check=False)  # noqa: S603, S607
    if run.returncode or "sorryAx" in run.stdout:
        print(run.stdout[:3000])
        return False
    return True


def planted(project: Project, folder: Path, work: Path) -> dict[str, Any]:
    target = folder.name.split("-")[0]
    rewrite = next(p for p in folder.iterdir() if p.stem == target).read_text()
    text = project.splice(target, rewrite)
    lean = work / "lean"
    lean.mkdir()
    with Runner(project, target, work) as runner:
        cases = [runner.encode(c) for c in project.cases().golden(target)]
        tests = checks.tests(runner, text, cases)
        translated = checks.translation(runner, target, text, cases, lean)
    verdict = judge(lean, (HERE / "answers" / target / "02-proof.lean").read_text(), 180)
    return {"target": target, "tests_pass": tests.ok, "translated": translated.ok, "note": translated.message, "accepted_with_the_right_proof": verdict.ok,
            "statement_is_false_in_lean": refuted(lean, (folder / "refute.lean").read_text())}  # fmt: skip


def main() -> int:
    project = Project(ROOT / "testbed" / "fleet")
    out: dict[str, Any] = {"accepted": {}, "planted": {}}
    with tempfile.TemporaryDirectory() as work:
        for target in project.targets:
            (Path(work) / target).mkdir()
            out["accepted"][target] = random_check(project, target, Path(work) / target)
            print(target, out["accepted"][target], flush=True)
        for folder in sorted(p for p in (HERE / "planted").iterdir() if p.is_dir()):
            (Path(work) / folder.name).mkdir()
            out["planted"][folder.name] = planted(project, folder, Path(work) / folder.name)
            print(folder.name, out["planted"][folder.name], flush=True)
    if len(sys.argv) > 1:
        Path(sys.argv[1]).write_text(json.dumps(out, indent=1) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
