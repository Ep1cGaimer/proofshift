"""pypdf, and what the checker has to know about `bits2byte` that the code itself doesn't say."""

from __future__ import annotations

import os
import random
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "src"))

from nightlemma.repo import Repo  # noqa: E402

HOME = Path(os.environ.get("PYPDF_HOME", "/home/user/pypdf-src"))
PYTHON = os.environ.get("PYPDF_PYTHON", "/usr/bin/python3")
COMMIT = "8ce5fdb"
TARGET = "bits2byte"
MODULE = "pypdf.generic._image_xobject"
# The bit depths a PDF image can have below 16. The one place that calls this function passes 2 or 4.
DEPTHS = [1, 2, 4, 8]


def packed(width: int, height: int, bits: int, colors: int) -> int:
    """How many bytes such an image has."""
    return max(0, height) * max(0, (width * colors * bits + 7) // 8)


def picture(rng: random.Random, width: int, height: int, bits: int, colors: int) -> bytes:
    """Something like a scan: smooth areas, some noise and white margins."""
    out = bytearray()
    row = packed(width, 1, bits, colors)
    for y in range(height):
        if y < height // 12:
            out += b"\xff" * row
        else:
            base = y * 255 // height
            out += bytes((base + (x >> 3) + rng.randrange(6)) & 255 if row // 12 < x else 255 for x in range(row))
    return bytes(out)


def small_cases() -> list[list[Any]]:
    """Every depth, one to four colors, empty and negative sizes, and data that is too short or too long."""
    rng = random.Random("bits2byte")
    cases = []
    for number in range(140):
        bits, colors = DEPTHS[number % 4], rng.choice([1, 1, 3, 4])
        size = (rng.choice([-1, 0, 1, 2, 3, 5, 7, 8, 9, 12]), rng.choice([-1, 0, 1, 2, 3, 4]))
        need = packed(*size, bits, colors)
        cases.append([rng.randbytes(max(0, need + rng.choice([0, 0, 0, -1, -2, 1, 3, -need]))), size, bits, colors, rng.random() < 0.5])
    return cases


def images() -> list[list[Any]]:
    """What it is timed on: a small icon, a two-bit drawing, and four-bit pictures in gray and in color."""
    rng = random.Random("images")
    return [[picture(rng, w, h, bits, colors), (w, h), bits, colors, scale] for w, h, bits, colors, scale in ((32, 32, 4, 1, False), (640, 480, 2, 1, False), (600, 400, 4, 1, True), (320, 240, 4, 3, True))]


def every_shape() -> list[list[Any]]:
    """The grid for the check on every front: every depth, colors, scaling, and shapes from nothing to a long row and a long column."""
    rng = random.Random("every shape")
    cases = []
    for bits in DEPTHS:
        for colors in (1, 3):
            for width, height in ((0, 0), (1, 1), (4, 4), (5, 3), (8, 8), (16, 16), (33, 7), (64, 64), (300, 300), (20000, 1), (1, 2000)):
                cases += [[picture(rng, width, height, bits, colors), (width, height), bits, colors, scale] for scale in (False, True)]
            cases.append([picture(rng, 8, 8, bits, colors)[:-3], (8, 8), bits, colors, True])
    return [*cases, [picture(rng, 1000, 1000, 4, 1), (1000, 1000), 4, 1, True]]


def pypdf(root: Path | None = None, trees: bool = True) -> Repo:
    repo = Repo(
        root or HOME / "start", "pypdf", HERE, python=PYTHON,
        externs=[{"name": "get_configuration", "pattern": "get_configuration()", "args": [], "ret": ["rec", "Configuration"], "raises": False}],
        space={"get_configuration": "pypdf._configuration:get_configuration"},
        warnings={("pypdf._utils", "logger_warning")},
        given={TARGET: {"bits": DEPTHS}},
        tests={MODULE: ["tests/generic/test_image_xobject.py", "tests/generic/test_image_inline.py", "tests/test_images.py", "tests/test_filters.py"]},
        extra_path=[str(HERE)],
    )  # fmt: skip
    repo.structs = {"Configuration": [("image_maximum_buffer_size", "int", None)]}
    repo.test_tree = HOME / "new"
    repo.test_flags = ["-o", "addopts=", "-p", "offline_marks"]
    repo.more[TARGET], repo.timed[TARGET] = small_cases, images
    repo.grids[TARGET] = every_shape
    repo.add_target(f"{MODULE}:{TARGET}")
    return repo
