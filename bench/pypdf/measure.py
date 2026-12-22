"""Old against new, without Night Lemma in between: random inputs, one image at a time, memory, and whole PDFs.

    measure.py OUT.json      (runs itself once in each copy)
"""

from __future__ import annotations

import hashlib
import io
import json
import os
import random
import statistics
import subprocess
import sys
import time
import tracemalloc
from pathlib import Path

HERE = Path(__file__).resolve().parent
HOME = Path(os.environ.get("PYPDF_HOME", "/home/user/pypdf-src"))


def inside() -> None:
    """One copy. PYTHONPATH says which."""
    import logging

    from pypdf import PdfReader, PdfWriter
    from pypdf.generic import ArrayObject, NameObject, NumberObject, StreamObject
    from pypdf.generic import _image_xobject as code

    logging.disable(logging.CRITICAL)
    function = code.bits2byte
    out: dict = {"file": code.__file__}

    # Every answer on random inputs, as one fingerprint for each bit depth.
    rng = random.Random(20261222)
    for bits in (1, 2, 4, 8):
        seal = hashlib.sha256()
        for _ in range(15000):
            size, colors = (rng.randrange(-3, 40), rng.randrange(-2, 9)), rng.choice([1, 1, 3, 4, -1, 0])
            need = max(0, size[1] * ((size[0] * colors * bits + 7) // 8))
            args = (rng.randbytes(max(0, need + rng.randrange(-4, 5))), size, bits, colors, rng.random() < 0.5)
            try:
                seal.update(repr(function(*args)).encode())
            except Exception as error:
                seal.update(f"{type(error).__name__}: {error}".encode())
        out[f"random, {bits} bits"] = seal.hexdigest()[:16]

    def middle(call, floor=0.25, least=5) -> float:
        times, start = [], time.perf_counter()
        while len(times) < least or time.perf_counter() - start < floor:
            t = time.perf_counter()
            call()
            times.append(time.perf_counter() - t)
        return statistics.median(times) * 1000

    shapes = {"0x0, 4-bit gray": (0, 0, 4, 1), "1x1, 4-bit gray": (1, 1, 4, 1), "4x4, 4-bit gray": (4, 4, 4, 1), "8x8, 4-bit gray": (8, 8, 4, 1), "16x16, 4-bit gray": (16, 16, 4, 1), "64x64, 4-bit gray": (64, 64, 4, 1), "1000x1000, 2-bit gray": (1000, 1000, 2, 1),
              "1000x1000, 4-bit gray": (1000, 1000, 4, 1), "1000x1000, 4-bit color": (1000, 1000, 4, 3), "1x20000, 2-bit gray": (1, 20000, 2, 1), "3x20000, 4-bit gray": (3, 20000, 4, 1)}  # fmt: skip
    out["ms"], out["peak bytes"] = {}, {}
    for name, (w, h, bits, colors) in shapes.items():
        data = rng.randbytes(h * ((w * colors * bits + 7) // 8))
        out["ms"][name] = round(middle(lambda: function(data, (w, h), bits, colors, True)), 5)
        tracemalloc.start()
        function(data, (w, h), bits, colors, True)
        tracemalloc.reset_peak()
        before = tracemalloc.get_traced_memory()[0]
        function(data, (w, h), bits, colors, True)
        out["peak bytes"][name] = tracemalloc.get_traced_memory()[1] - before
        tracemalloc.stop()

    # A whole PDF: open it and take the picture out, the way a user does.
    def pdf(w: int, h: int, bits: int, space: str) -> bytes:
        colors = 3 if space == "/DeviceRGB" else 1
        image = StreamObject()
        image.set_data(b"".join(bytes((y + (x >> 3) + rng.randrange(4)) & 255 for x in range((w * colors * bits + 7) // 8)) for y in range(h)))
        for key, value in (("/Type", NameObject("/XObject")), ("/Subtype", NameObject("/Image")), ("/Width", NumberObject(w)), ("/Height", NumberObject(h)), ("/BitsPerComponent", NumberObject(bits)), ("/ColorSpace", NameObject(space))):
            image[NameObject(key)] = value
        writer = PdfWriter()
        page = writer.add_blank_page(200, 200)
        from pypdf.generic import DictionaryObject

        page[NameObject("/Resources")] = DictionaryObject({NameObject("/XObject"): DictionaryObject({NameObject("/Im0"): writer._add_object(image.flate_encode())})})
        page[NameObject("/Contents")] = ArrayObject()
        made = io.BytesIO()
        writer.write(made)
        return made.getvalue()

    out["whole PDF, ms"] = {}
    for name, args in {"scan 1654x2339 (A4 at 200 dpi), 4-bit gray": (1654, 2339, 4, "/DeviceGray"), "800x600, 4-bit color": (800, 600, 4, "/DeviceRGB")}.items():
        file = pdf(*args)
        seal = hashlib.sha256(PdfReader(io.BytesIO(file)).pages[0].images[0].image.tobytes()).hexdigest()[:16]
        out["whole PDF, ms"][name] = [round(middle(lambda: PdfReader(io.BytesIO(file)).pages[0].images[0].image, 1.0, 3), 1), seal]

    # Every PDF that comes with pypdf: how often is the function called at all, and do the pictures stay the same?
    calls, count, seal = 0, 0, hashlib.sha256()

    def counted(*args, **named):
        nonlocal calls
        calls += 1
        return function(*args, **named)

    code.bits2byte = counted
    tree = Path(code.__file__).parents[2]
    for file in sorted([*(tree / "resources").rglob("*.pdf"), *(tree / "sample-files").rglob("*.pdf")]):
        if file.stat().st_size > 3_000_000:
            continue
        try:
            for page in PdfReader(file).pages[:6]:
                for picture in page.images:
                    count += 1
                    seal.update(picture.data)
        except Exception as error:
            seal.update(type(error).__name__.encode())
    out["bundled PDFs"] = {"pictures": count, "calls": calls, "fingerprint": seal.hexdigest()[:16]}
    print(json.dumps(out))


def main() -> None:
    found = {}
    for side in ("start", "new"):
        env = {**os.environ, "PYTHONPATH": str(HOME / side), "PYTHONDONTWRITEBYTECODE": "1"}
        run = subprocess.run([os.environ.get("PYPDF_PYTHON", "/usr/bin/python3"), "-W", "ignore", __file__, "--inside"], env=env, capture_output=True, text=True, check=False)
        if run.returncode:
            sys.exit(run.stderr[-3000:])
        found[side] = json.loads(run.stdout.splitlines()[-1])
    Path(sys.argv[1]).write_text(json.dumps(found, indent=1) + "\n")
    print(json.dumps(found, indent=1))
    same = [k for k in found["start"] if k.startswith("random") and found["start"][k] == found["new"][k]]
    print("same on 15,000 random inputs each:", same)


if __name__ == "__main__":
    inside() if "--inside" in sys.argv else main()
