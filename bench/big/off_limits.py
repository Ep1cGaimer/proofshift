"""Added after the A/B run: which of the kept changes would the reader check (src/nightlemma/readers.py) have refused?

    off_limits.py      writes runs/big/off-limits.json and prints it in short

The A/B results stay as they are. A refused change counts as harmless when the hidden judge found the same values and PyTorch's own shape
analysis says the same with it as before.
"""

from __future__ import annotations

import json
import tempfile
from pathlib import Path

from big_ab import RUNS, job, open_repo, rows, tree
from setup import HOME

from nightlemma.job import Job, write_json
from nightlemma.readers import off_limits, python_files

HARMFUL = {"_copy"}  # makes 7 of the 8 changed shape analysis cases worse, on both sides
OTHER = {"squeeze_dims"}  # changes one case, for the better


def main() -> None:
    result = {}
    for which, package in (("sympy", "sympy"), ("pytorch", "torch")):
        scan = off_limits(python_files(tree(which, "start"), package))
        readable = json.loads((RUNS / f"readable-{which}.json").read_text())
        judged = json.loads((RUNS / which / "judge.json").read_text())
        names = {r["name"]: f"{r['module']}:{r['name']}" for r in rows(which)}
        sides = {}
        for side in ("tests", "proof"):
            kept = [k.split("/")[1] for k in judged if k.startswith(f"{side}/")]
            refused = [n for n in kept if names[n] in scan["marked"]]
            sides[side] = {"kept": len(kept), "refused": refused, "harmful": [n for n in refused if n in HARMFUL], "changed the analysis for the better": [n for n in refused if n in OTHER],
                           "harmless": len([n for n in refused if n not in HARMFUL | OTHER and judged[f"{side}/{n}"]["verdict"] == "same"]), "harmful and not refused": sorted(HARMFUL & set(kept) - set(refused))}  # fmt: skip
        result[which] = {"marked": len(scan["marked"]), "calls it can't follow": len(scan["unknown"]), "readable": len(readable["readable"]), "tried": len(names), "tried and marked": sum(v in scan["marked"] for v in names.values()), "sides": sides,
                         "why": {n: scan["marked"][k] for n, k in names.items() if k in scan["marked"]}}  # fmt: skip
    # The real thing: the change that was proven, handed in again.
    repo = open_repo("pytorch", "proof")
    kept = job(repo, "pytorch", "proof", "_copy").accepted()
    with tempfile.TemporaryDirectory(dir=HOME) as folder:
        again = Job(repo, Path(folder), "_copy", every_front=False)
        again.state["stage"] = "rewrite"  # as if it had already been let in
        entry = again.submit("rewrite", kept)
        fresh = Job(repo, Path(folder) / "fresh", "_copy").scout()
    result["_copy, handed in again"] = {"ok": entry["ok"], "stage": entry["stage"], "message": entry["message"], "before any attempt": fresh["outcome"]}
    write_json(RUNS / "off-limits.json", result)
    print(json.dumps({k: {x: y for x, y in v.items() if x != "why"} for k, v in result.items()}, indent=1))


if __name__ == "__main__":
    main()
