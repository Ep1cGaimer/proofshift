"""The 882 calls that the real PDFs make, on PyPy: old, old again and new. Every PDF has a fresh process, as when pypdf opens one file.

    python pypy_real.py CALLS_FOLDER BASE/_image_xobject.py NEW/_image_xobject.py OUT.json CENSUS.jsonl ...

Each call runs once, in the order of the file, so the time that PyPy needs to compile counts too. One more run has all files in one process.
"""

import json
import pickle
import statistics
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
RUNS = 15


def one(path: str, folder: str, *names: str) -> None:
    sys.path.insert(0, str(HERE))
    from pypy import load

    function, _ = load(path)
    took = 0.0
    for name in json.loads(sys.stdin.read()):
        with open(f"{folder}/{name}", "rb") as file:
            args = pickle.load(file)
        start = time.perf_counter()
        function(*args)
        took += time.perf_counter() - start
    print(took * 1e3)


def main(folder: str, base: str, new: str, out: str, *census: str) -> None:
    files = [json.loads(line) for name in census for line in Path(name).read_text().splitlines()]
    todo = {f["file"].split("/")[-1]: [c[6] for c in f["calls"]] for f in files if f["calls"]}
    todo["all in one process"] = [c for calls in todo.values() for c in calls]
    rows = []
    for name, calls in todo.items():
        took = {"old": [], "old again": [], "new": []}
        for turn in range(RUNS):
            for who in sorted(took, reverse=turn % 2 == 1):
                run = subprocess.run(["taskset", "-c", "2", "pypy3", __file__, "one", new if who == "new" else base, folder], input=json.dumps(calls), capture_output=True, text=True, check=True)
                took[who].append(float(run.stdout))
        ms = {k: statistics.median(v) for k, v in took.items()}
        rows.append({"file": name, "calls": len(calls), **{f"{k} ms": round(v, 3) for k, v in ms.items()}, "copy": round(ms["old again"] / ms["old"], 3), "ratio": round(ms["new"] / ms["old"], 3)})
        print(rows[-1], flush=True)
    Path(out).write_text(json.dumps(rows, indent=1) + "\n")


if __name__ == "__main__":
    one(*sys.argv[2:]) if sys.argv[1] == "one" else main(*sys.argv[1:])
