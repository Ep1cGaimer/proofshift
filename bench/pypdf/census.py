"""How often does `bits2byte` run on real PDFs? Every file of the sets in CHECK_PLAN.md, every page, every image.

    census.py run OUT.jsonl CALLS_FOLDER SET=FOLDER ...     (with the old code; goes on where it stopped)
    census.py one TREE FILE CALLS_FOLDER                    (one file, in a process of its own)
"""

from __future__ import annotations

import hashlib
import json
import os
import pickle
import resource
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HOME = Path(os.environ.get("PYPDF_HOME", "/home/user/pypdf-src"))
PYTHON = os.environ.get("PYPDF_PYTHON", "/usr/bin/python3")
LIMIT = 300


def one(file: str, keep: str) -> None:
    import logging
    import warnings

    from pypdf import PdfReader
    from pypdf.generic import _image_xobject as code

    warnings.simplefilter("ignore")
    logging.disable(logging.CRITICAL)
    resource.setrlimit(resource.RLIMIT_AS, (5 << 30, 5 << 30))
    calls, inside, function = [], 0.0, code.bits2byte

    def counted(data, size, bits, colors=1, scale=False):
        nonlocal inside
        start = time.perf_counter()
        try:
            return function(data, size, bits, colors, scale)
        finally:
            inside += time.perf_counter() - start
            seal = hashlib.sha256(repr((hashlib.sha256(data).hexdigest(), tuple(size), bits, colors, scale)).encode()).hexdigest()[:20]
            calls.append([int(size[0]), int(size[1]), bits, colors, scale, len(data), seal, type(data).__name__])
            if keep != "-" and not (path := Path(keep) / seal).exists():
                path.write_bytes(pickle.dumps((bytes(data), (int(size[0]), int(size[1])), bits, colors, scale)))

    code.bits2byte = counted
    out = {"pages": 0, "images": 0, "image errors": {}, "calls": calls}
    seal, start = hashlib.sha256(), time.perf_counter()
    try:
        reader = PdfReader(file)
        for page in reader.pages:
            out["pages"] += 1
            try:
                pictures = page.images
                names = pictures.keys()
            except Exception as error:
                out["image errors"][type(error).__name__] = out["image errors"].get(type(error).__name__, 0) + 1
                continue
            for name in names:
                try:
                    seal.update(pictures[name].data)
                    out["images"] += 1
                except Exception as error:
                    seal.update(type(error).__name__.encode())
                    out["image errors"][type(error).__name__] = out["image errors"].get(type(error).__name__, 0) + 1
    except Exception as error:
        out["stopped"] = f"{type(error).__name__}: {error}"[:120]
    print(json.dumps({**out, "seconds": round(time.perf_counter() - start, 4), "seconds in bits2byte": round(inside, 5), "seal": seal.hexdigest()[:16]}))


def call(tree: Path, file: Path, keep: str) -> dict:
    env = {**os.environ, "PYTHONPATH": str(tree), "PYTHONDONTWRITEBYTECODE": "1", "PYTHONHASHSEED": "0"}
    try:
        run = subprocess.run([PYTHON, "-W", "ignore", __file__, "one", str(file), keep], env=env, capture_output=True, text=True, timeout=LIMIT, check=False)
    except subprocess.TimeoutExpired:
        return {"stopped": f"not done after {LIMIT} s"}
    return json.loads(run.stdout.splitlines()[-1]) if run.returncode == 0 and run.stdout else {"stopped": f"the process ended with {run.returncode}: {run.stderr[-120:]}"}


def main(out: Path, keep: str, *sets: str) -> None:
    done = {(r["set"], r["file"]) for r in map(json.loads, out.read_text().splitlines())} if out.exists() else set()
    work = [(name, Path(folder), p) for name, folder in (s.split("=") for s in sets) for p in sorted(Path(folder).rglob("*")) if p.suffix.lower() == ".pdf"]
    work = [(n, p.relative_to(f).as_posix(), p) for n, f, p in work if (n, p.relative_to(f).as_posix()) not in done]
    with out.open("a") as file, ThreadPoolExecutor(int(os.environ.get("AT_ONCE", "4"))) as pool:
        for (name, short, _), row in zip(work, pool.map(lambda w: call(HOME / "forkcheck" / "base", w[2], keep), work), strict=True):
            file.write(json.dumps({"set": name, "file": short, **row}) + "\n")
            file.flush()


if __name__ == "__main__":
    one(sys.argv[2], sys.argv[3]) if sys.argv[1] == "one" else main(Path(sys.argv[2]), *sys.argv[3:])
