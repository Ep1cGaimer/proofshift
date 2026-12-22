"""Old and new `bits2byte` on PyPy at every shape of the gate, and around the switch. Each shape and version has a fresh process.

    python pypy_every.py GATE.json BASE/_image_xobject.py NEW/_image_xobject.py OUT.json

What PyPy compiled before changes how fast the next call is. So nothing else runs in the process. Versions take turns, 3 processes each.
A shape that comes out more than 2% slower is measured again with 11 processes each, and that counts.
"""

import json
import queue
import re
import statistics
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
CORES = (1, 2, 3)
PROBE = f"""
import json, random, sys, time
sys.path.insert(0, {str(HERE)!r})
from pypy import load
function, _ = load(sys.argv[1])
size, width, height, bits, colors, scale = json.loads(sys.argv[2])
data = random.Random(1).randbytes(size)
loops, took = max(1, 400_000 // max(20, width * height * colors)), []
end = time.perf_counter() + 0.5
while time.perf_counter() < end or len(took) < 12:
    start = time.perf_counter()
    for _ in range(loops):
        function(data, (width, height), bits, colors, scale)
    took.append((time.perf_counter() - start) / loops * 1e6)
took = sorted(took[len(took) // 2:])
print(took[len(took) // 4])
"""


def shapes(gate: str) -> list[list]:
    found = []
    for point in json.loads(Path(gate).read_text())["points"]:
        n, w, h, bits, colors, scale = re.search(r"data: (\d+) bytes, size=\[(-?\d+), (-?\d+)\], bits=(\d+), colors=(\d+), scale=(\w+)", point["what"]).groups()
        found.append([int(n), int(w), int(h), int(bits), int(colors), scale == "true"])
    # The switch: 8 rows, 64 bytes a row and 4,096 bytes. Just below and just at it, and the shapes where the earlier versions lost.
    for bits in (1, 2, 4, 8):
        per = 8 // bits
        for w, h in ((64 * per, 64), (63 * per, 66), (64 * per, 63), (512 * per, 8), (585 * per, 7), (63 * per + 1, 65), (32, 128), (33, 125), (133, 133), (256, 250)):
            found.append([h * ((w * bits + 7) // 8), w, h, bits, 1, False])
    return [s for i, s in enumerate(found) if s not in found[:i]]


def main(gate: str, base: str, new: str, out: str) -> None:
    free: queue.Queue = queue.Queue()
    for core in CORES:
        free.put(core)

    def one(shape: list, times: int) -> dict:
        core, got = free.get(), {base: [], new: []}
        for turn in range(times):
            for file in (base, new) if turn % 2 else (new, base):
                got[file].append(float(subprocess.run(["taskset", "-c", str(core), "pypy3", "-c", PROBE, file, json.dumps(shape)], capture_output=True, text=True, check=True).stdout))
        free.put(core)
        old_us, new_us = statistics.median(got[base]), statistics.median(got[new])
        return {"bytes, width, height, bits, colors, scale": shape, "old us": old_us, "new us": new_us, "ratio": round(new_us / old_us, 3), "times": times, "all": [got[base], got[new]]}

    todo = shapes(gate)
    with ThreadPoolExecutor(len(CORES)) as pool:
        rows = list(pool.map(lambda s: one(s, 3), todo))
        again = [i for i, r in enumerate(rows) if r["ratio"] > 1.02]
        print(f"{len(rows)} shapes, {len(again)} measured again", flush=True)
        for i, row in zip(again, pool.map(lambda i: one(todo[i], 11), again)):
            rows[i] = {**row, "first": rows[i]["ratio"]}
    Path(out).write_text(json.dumps(rows, indent=1) + "\n")
    ratios = sorted(r["ratio"] for r in rows)
    print("new/old least", ratios[0], "middle", ratios[len(ratios) // 2], "most", ratios[-1])
    for r in sorted(rows, key=lambda r: -r["ratio"])[:15]:
        print({k: v for k, v in r.items() if k != "all"})


if __name__ == "__main__":
    main(*sys.argv[1:])
