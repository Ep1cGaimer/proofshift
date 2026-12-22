"""The check on every front, with another Python than the one that the change was tuned on.

    every_python.py OUT_FOLDER copy|change PYTHON NAME
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from tempfile import mkdtemp

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parents[1] / "src"), str(HERE)]

from desk import RUN
from setup import TARGET, pypdf

from nightlemma import fronts
from nightlemma.job import Job

if __name__ == "__main__":
    folder, what, python, name = Path(sys.argv[1]), *sys.argv[2:5]
    repo = pypdf()
    rewrite = Job(repo, RUN, TARGET).accepted() if what == "change" else None
    repo.python = python
    found = fronts.check(repo, TARGET, Path(mkdtemp(prefix="every-python-")), repo.splice(TARGET, rewrite) if rewrite else None, rewrite)
    ratios = sorted(p.ratio for p in found.points)
    print(name, what, "passes" if found.ok else "FAILS", f"{len(found.points)} points; new/old least {ratios[0]:.3f}, middle {ratios[len(ratios) // 2]:.3f}, most {ratios[-1]:.3f}; slower {sum(p.slower for p in found.points)}, more memory {sum(p.hungrier for p in found.points)}", flush=True)
    if not found.ok:
        print(found.message()[:1500])
    folder.mkdir(parents=True, exist_ok=True)
    (folder / f"{name}-{what}.json").write_text(json.dumps(found.as_dict(), indent=1) + "\n")
