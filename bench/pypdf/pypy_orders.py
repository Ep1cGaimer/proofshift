"""Old and new `bits2byte` on PyPy when many different pictures go through one process, in several orders.

    python pypy_orders.py BASE/_image_xobject.py NEW/_image_xobject.py OUT.json

PyPy compiles while it runs, and how well depends on what came first. So here every process works through all shapes: small ones first,
large ones first, and six times in a random order that is the same for old, old again and new.
"""

import json
import random
import statistics
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
CORES = (2, 3)
SIZES = [(4, 4), (20, 20), (33, 7), (64, 64), (1, 2000), (32, 128), (133, 133), (256, 64), (128, 64), (512, 64), (256, 250), (640, 440), (4096, 8), (1000, 1000)]
SHAPES = [(w, h, b, c) for w, h in SIZES for b, c in ((2, 1), (4, 1), (4, 3), (1, 1), (8, 1))]


def in_order(name: str) -> list:
    shapes = sorted(SHAPES, key=lambda s: s[0] * s[1] * s[3])
    if name == "large first":
        shapes.reverse()
    elif name != "small first":
        random.Random(name).shuffle(shapes)
    return shapes


def speed(path: str, order: str) -> None:
    sys.path.insert(0, str(HERE))
    from pypy import load

    function, _ = load(path)
    pick, out = random.Random(7), []
    for width, height, bits, colors in in_order(order):
        data = pick.randbytes(height * ((width * colors * bits + 7) // 8))
        loops, took = max(1, 200_000 // max(20, width * height * colors)), []
        for _ in range(25):
            start = time.perf_counter()
            for _ in range(loops):
                function(data, (width, height), bits, colors, True)
            took.append((time.perf_counter() - start) / loops * 1e6)
        out.append([[width, height, bits, colors], sorted(took[10:])[7]])
    print(json.dumps(out))


def main(base: str, new: str, out: str) -> None:
    orders = ["small first", "large first", *(f"random {i}" for i in range(1, 7))]
    jobs = [(o, who, turn) for o in orders for turn in range(3) for who in ("old", "old again", "new")]

    def run(n_job):
        n, (order, who, _) = n_job
        text = subprocess.run(["taskset", "-c", str(CORES[n % len(CORES)]), "pypy3", __file__, "speed", new if who == "new" else base, order], capture_output=True, text=True, check=True).stdout
        return {tuple(s): t for s, t in json.loads(text)}

    with ThreadPoolExecutor(len(CORES)) as pool:
        done = dict(zip(jobs, pool.map(run, enumerate(jobs))))
    rows = []
    for order in orders:
        for shape in in_order(order):
            took = {who: statistics.median(done[order, who, t][shape] for t in range(3)) for who in ("old", "old again", "new")}
            rows.append({"order": order, "width, height, bits, colors": shape, **{f"{k} us": round(v, 3) for k, v in took.items()}, "old again": round(took["old again"] / took["old"], 3), "new": round(took["new"] / took["old"], 3)})
    Path(out).write_text(json.dumps(rows, indent=1) + "\n")
    for order in orders:
        some = [r for r in rows if r["order"] == order]
        print(order, "| copy", sorted(r["old again"] for r in some)[-3:], "| new", sorted((r["new"], r["width, height, bits, colors"]) for r in some)[-4:])


if __name__ == "__main__":
    speed(*sys.argv[2:]) if sys.argv[1] == "speed" else main(*sys.argv[1:])
