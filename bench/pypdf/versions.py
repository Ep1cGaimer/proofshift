"""Old against new on every supported Python, without Night Lemma in between: random inputs, odd arguments and the calls from real PDFs.

    versions.py OUT.json CALLS_FOLDER PYTHON...      (runs itself in each)
"""

from __future__ import annotations

import hashlib
import json
import os
import pickle
import random
import subprocess
import sys
from pathlib import Path

HOME = Path(os.environ.get("PYPDF_HOME", "/home/user/pypdf-src"))
EXTRA = os.environ.get("TYPING_EXTENSIONS", "/home/user/pdfs/typing310")  # only Python 3.10 needs it


def inside(calls: str) -> None:
    import logging

    try:
        import PIL.Image  # noqa: F401
    except ImportError:  # not installed for this Python. The function doesn't use it, but its file imports it
        import types

        stand_in = types.ModuleType("PIL")
        stand_in.Image, stand_in.UnidentifiedImageError = types.ModuleType("PIL.Image"), OSError
        stand_in.Image.Image, stand_in.__version__ = object, "none"
        sys.modules |= {"PIL": stand_in, "PIL.Image": stand_in.Image}
    sys.set_int_max_str_digits(0) if hasattr(sys, "set_int_max_str_digits") else None
    from pypdf.generic import _image_xobject as code

    said: list = []

    class Keep(logging.Handler):
        def emit(self, record):
            said.append((record.name, record.levelname, record.getMessage()))

    logging.getLogger("pypdf").addHandler(Keep())

    def answer(*args) -> str:
        said.clear()
        try:
            got = code.bits2byte(*args)
            return f"{type(got).__name__} {hashlib.sha256(got).hexdigest()[:24]} {len(got)} {said}"
        except Exception as error:
            return f"{type(error).__name__}: {error} {said}"

    out: dict = {"python": sys.version.split()[0] + (" PyPy" if "PyPy" in sys.version else "")}
    rng, seal = random.Random(20261223), []
    for _ in range(20000):
        bits, size, colors = rng.choice([1, 2, 4, 8]), (rng.randrange(-3, 130), rng.randrange(-2, 70)), rng.choice([1, 1, 3, 4, -1, 0])
        need = max(0, size[1] * ((size[0] * colors * bits + 7) // 8))
        seal.append(answer(rng.randbytes(max(0, need + rng.randrange(-4, 5))), size, bits, colors, rng.random() < 0.5))
    out["random"] = seal
    odd = {}
    body = random.Random(5).randbytes(20000)
    for name, size in (("small", (9, 5)), ("large", (100, 80))):
        for bits in (-1, 0, 3, 5, 6, 7, 9, 16, "4", 4.0, None):
            odd[f"{name}, bits={bits!r}"] = answer(body, size, bits, 1, True)
        for kind in (bytearray, memoryview, list):
            for cutoff in (20000, 10):
                odd[f"{name}, {kind.__name__} of {cutoff}"] = answer(kind(body[:cutoff]), size, 4, 1, True)
        odd[f"{name}, text"] = answer("x" * 20000, size, 4, 1, True)
        odd[f"{name}, size as a list"] = answer(body, list(size), 4, 1, True)
        odd[f"{name}, size of floats"] = answer(body, (float(size[0]), float(size[1])), 4, 1, True)
        odd[f"{name}, colors as text"] = answer(body, size, 4, "1", True)
        odd[f"{name}, scale=None"] = answer(body, size, 4, 1, None)
        odd[f"{name}, bits=True"] = answer(body, size, True, 1, False)
    odd["three numbers in size"] = answer(body, (9, 5, 1), 4, 1, True)
    odd["one number in size"] = answer(body, (9,), 4, 1, True)
    for size in ((0, 0), (0, 5), (5, 0), (-4, -4), (-100, 100), (100, -100)):
        odd[f"size={size}"] = answer(body, size, 4, 1, True)
    odd["over the limit"] = answer(b"", (100000, 100000), 4, 1, True)
    out["odd"] = odd
    out["real"] = {p.name: answer(*pickle.loads(p.read_bytes())) for p in sorted(Path(calls).iterdir())}
    print(json.dumps(out))


def main(target: Path, calls: str, *pythons: str) -> None:
    found = {}
    for python in pythons:
        rows = {}
        for side in ("base", "branch"):
            env = {**os.environ, "PYTHONPATH": os.pathsep.join([str(HOME / "forkcheck" / side), *([EXTRA] if "3.10" in python else [])]), "PYTHONDONTWRITEBYTECODE": "1"}
            run = subprocess.run([python, "-S", "-W", "ignore", __file__, "--inside", calls], env=env, capture_output=True, text=True, check=False)
            if run.returncode:
                sys.exit(f"{python}: {run.stderr[-2000:]}")
            rows[side] = json.loads(run.stdout.splitlines()[-1])
        old, new = rows["base"], rows["branch"]
        row = {"random": [len(old["random"]), sum(a != b for a, b in zip(old["random"], new["random"], strict=True))], "real": [len(old["real"]), [k for k in old["real"] if old["real"][k] != new["real"][k]]],
               "odd": [len(old["odd"]), {k: [old["odd"][k], new["odd"][k]] for k in old["odd"] if old["odd"][k] != new["odd"][k]}]}  # fmt: skip
        found[old["python"]] = row
        print(old["python"], "different: random", row["random"][1], "of", row["random"][0], "| real", len(row["real"][1]), "of", row["real"][0], "| odd", len(row["odd"][1]), "of", row["odd"][0], flush=True)
    target.write_text(json.dumps(found, indent=1) + "\n")


if __name__ == "__main__":
    inside(sys.argv[2]) if sys.argv[1] == "--inside" else main(Path(sys.argv[1]), *sys.argv[2:])
