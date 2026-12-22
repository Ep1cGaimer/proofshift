"""How much do two copies of the same code differ in this measurement? Sets the noise limit, before any rewrite is measured.

    calibrate.py OUT.json
"""

from __future__ import annotations

import json
import os
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parents[1] / "src"), str(HERE)]

from every import changes  # noqa: E402

from nightlemma import fronts  # noqa: E402

LIMITS = (0.0, 0.01, 0.02, 0.03, 0.05)


def main(out: Path) -> None:
    found = json.loads(out.read_text()) if out.exists() else {}
    for name, project, target, _ in changes():
        if name in found:
            continue
        # With a limit of nothing every point that looks slower is measured three times; `low` then says which limit it would still have passed.
        with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR")) as work:
            row = {}
            for limit in LIMITS:
                got = fronts.check(project, target, Path(work), None, None, tolerance=limit)
                row[str(limit)] = {"slower": [p.what for p in got.points if p.slower], "hungrier": [p.row() for p in got.points if p.hungrier], "lasting": got.lasting, "tested": len(got.points)}
                if not row[str(limit)]["slower"]:
                    break
        found[name] = row
        print(name, {k: (len(v["slower"]), len(v["hungrier"]), v["lasting"], v["tested"]) for k, v in row.items()}, flush=True)
        out.write_text(json.dumps(found, indent=1) + "\n")
    for limit in LIMITS:
        # A function passes at a limit when it passed there or at a smaller one.
        bad = [n for n, row in found.items() if not any(float(k) <= limit and not v["slower"] for k, v in row.items())]
        print(f"noise limit {limit:.0%}: {len(bad)} of {len(found)} copies refused", bad[:6])


if __name__ == "__main__":
    main(Path(sys.argv[1]))
