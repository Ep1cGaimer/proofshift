"""Shapes that neither the model nor the gate's grid had: old against new on random pictures, for results, speed and memory.

    unseen.py OUT.json [how many]
"""

from __future__ import annotations

import json
import random
import sys
from pathlib import Path
from tempfile import mkdtemp

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parents[1] / "src"), str(HERE)]

from desk import RUN  # noqa: E402
from setup import DEPTHS, TARGET, packed, pypdf  # noqa: E402

from nightlemma import fronts  # noqa: E402
from nightlemma.job import Job  # noqa: E402


def shapes(count: int) -> list[list]:
    rng = random.Random("shapes that nobody saw")
    cases = []
    while len(cases) < count:
        # Even on a logarithmic scale, so that tiny, narrow and large pictures all come up.
        size = (round(2 ** rng.uniform(0, 11)), round(2 ** rng.uniform(0, 11)))
        bits, colors = rng.choice(DEPTHS), rng.choice([1, 3, 4])
        if size[0] * size[1] * colors <= 700_000:
            cases.append([rng.randbytes(packed(*size, bits, colors) + rng.choice([0, 0, 0, -1, 5])), size, bits, colors, rng.random() < 0.5])
    return cases


if __name__ == "__main__":
    repo = pypdf()
    rewrite = Job(repo, RUN, TARGET).accepted()
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 200
    repo.grids[TARGET] = lambda: shapes(count)
    text, work = repo.splice(TARGET, rewrite), Path(mkdtemp(prefix="unseen-"))
    with repo.runner(TARGET, work) as runner:
        runner.load("new", text)
        cases = [runner.encode(c) for c in shapes(count)]
        same = sum(a == b for a, b in zip(runner.calls("old", cases, 600), runner.calls("new", cases, 600), strict=True))
    found = fronts.check(repo, TARGET, work, text, rewrite)
    print(f"same results on {same} of {count}")
    print(found.message())
    gains = sorted(p.ratio for p in found.points)
    print("time new/old: least", gains[0], "middle", gains[len(gains) // 2], "most", gains[-1], "| most memory over the original:", max(p.new_bytes - p.old_bytes for p in found.points), "bytes")
    Path(sys.argv[1]).write_text(json.dumps({"same results": same, "of": count, **found.as_dict()}, indent=1) + "\n")
