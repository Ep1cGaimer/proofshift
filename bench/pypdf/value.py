"""What does the change gain on whole PDFs? Every file of the census that uses `bits2byte`, old and new in turn.

    value.py CENSUS.jsonl OUT.json SET=FOLDER ...
    value.py one FILE time|memory      (one file, in a process of its own)
"""

from __future__ import annotations

import hashlib
import json
import os
import statistics
import subprocess
import sys
import time
from pathlib import Path

HOME = Path(os.environ.get("PYPDF_HOME", "/home/user/pypdf-src"))
PYTHON = os.environ.get("PYPDF_PYTHON", "/usr/bin/python3")
TIMES = 5


def one(file: str, what: str) -> None:
    import logging
    import re
    import tracemalloc

    from PIL import Image
    from pypdf import PdfReader

    Image.init()
    said = []
    logging.getLogger().addHandler(type("Keep", (logging.Handler,), {"emit": lambda _, record: said.append(record.getMessage())})())
    seal = hashlib.sha256()
    if what == "memory":
        tracemalloc.start()
    start = time.perf_counter()
    for page in PdfReader(file).pages:
        try:
            names = page.images.keys()
        except Exception as error:
            said.append(repr(error))
            continue
        for name in names:
            try:
                seal.update(page.images[name].data)
            except Exception as error:
                said.append(repr(error))
    seconds = time.perf_counter() - start
    # Some messages name an object with its address in memory, which is new in every process.
    peak = tracemalloc.get_traced_memory()[1] if what == "memory" else 0
    print(json.dumps({"seconds": seconds, "peak": peak, "seal": seal.hexdigest()[:16] + hashlib.sha256(re.sub(r"(IndirectObject\(\d+, \d+), \d+", r"\1", repr(said)).encode()).hexdigest()[:16], "said": len(said)}))


def call(tree: str, file: Path, what: str) -> dict:
    env = {**os.environ, "PYTHONPATH": str(HOME / "forkcheck" / tree), "PYTHONDONTWRITEBYTECODE": "1", "PYTHONHASHSEED": "0"}
    run = subprocess.run([PYTHON, "-W", "ignore", __file__, "one", str(file), what], env=env, capture_output=True, text=True, check=True)
    return json.loads(run.stdout.splitlines()[-1])


def main(census: Path, out: Path, *sets: str) -> None:
    folders = {name: Path(folder) for name, folder in (s.split("=") for s in sets)}
    rows = []
    for r in map(json.loads, census.read_text().splitlines()):
        if not r.get("calls"):
            continue
        file = folders[r["set"]] / r["file"]
        runs = {"base": [], "branch": []}
        for turn in range(TIMES):
            for tree in ("base", "branch") if turn % 2 == 0 else ("branch", "base"):
                runs[tree].append(call(tree, file, "time"))
        peak = {tree: call(tree, file, "memory") for tree in runs}
        seals = {x["seal"] for found in runs.values() for x in found} | {x["seal"] for x in peak.values()}
        old, new = (statistics.median(x["seconds"] for x in runs[t]) * 1000 for t in ("base", "branch"))
        rows.append({"set": r["set"], "file": r["file"], "images": r["images"], "calls": len(r["calls"]), "old ms": round(old, 2), "new ms": round(new, 2), "old peak": peak["base"]["peak"], "new peak": peak["branch"]["peak"], "same": len(seals) == 1, "all ms": {t: [round(x["seconds"] * 1000, 2) for x in runs[t]] for t in runs}})
        print({k: v for k, v in rows[-1].items() if k != "all ms"}, flush=True)
    out.write_text(json.dumps(rows, indent=1) + "\n")


if __name__ == "__main__":
    one(*sys.argv[2:]) if sys.argv[1] == "one" else main(Path(sys.argv[1]), Path(sys.argv[2]), *sys.argv[3:])
