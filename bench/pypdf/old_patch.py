"""The first pypdf change, made before the rule, through the check on every front: old_patch.py OUT.json"""

from __future__ import annotations

import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parents[1] / "src"), str(HERE)]

from setup import TARGET, pypdf  # noqa: E402

from nightlemma import fronts  # noqa: E402

if __name__ == "__main__":
    repo, folder = pypdf(), HERE.parents[1] / "runs" / "pypdf" / "functions" / TARGET
    state = json.loads((folder / "state.json").read_text())
    rewrite = (folder / state["attempts"][state["rewrite"] - 1]["file"]).read_text()
    found = fronts.check(repo, TARGET, Path("/tmp/old-patch"), repo.splice(TARGET, rewrite), rewrite)
    print(found.message())
    print({k: v for k, v in found.as_dict().items() if k != "points"})
    Path(sys.argv[1]).write_text(json.dumps(found.as_dict(), indent=1) + "\n")
