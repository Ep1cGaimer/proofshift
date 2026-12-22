"""Old and new `bits2byte` alone, for a PyPy that is too old to import pypdf. Run it with that PyPy.

    pypy3 pypy.py same BASE/_image_xobject.py BRANCH/_image_xobject.py 5000
    pypy3 pypy.py speed BASE/_image_xobject.py      (and again for BRANCH, a few times in turn)
"""

import ast
import json
import random
import sys
import time

NAMES = ("_split_bytes", "_unpack_rows", "bits2byte")


def load(path):
    tree = ast.parse(open(path).read())
    parts = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name in NAMES]
    said = []
    limits = type("Limits", (), {"image_maximum_buffer_size": 75_000_000})()
    env = {
        "logger_warning": lambda text, source: said.append(text),
        "get_configuration": lambda: limits,
        "LimitReachedError": type("LimitReachedError", (Exception,), {}),
    }
    exec(compile(ast.Module(parts, []), path, "exec"), env)
    return env["bits2byte"], said


def answer(version, args):
    function, said = version
    said.clear()
    try:
        return function(*args), list(said)
    except Exception as error:
        return type(error).__name__, str(error), list(said)


SHAPES = [(w, h, b, c) for w, h in ((0, 0), (1, 1), (2, 4), (8, 8), (16, 16), (20, 20), (31, 200), (64, 7), (64, 64), (133, 133), (640, 440), (1000, 1000)) for b, c in ((2, 1), (4, 1), (4, 3))]


def same(base, branch, count):
    """How many random inputs give different answers."""
    old, new = load(base), load(branch)
    pick = random.Random(7)
    differ = 0
    for _ in range(int(count)):
        size, bits, colors = (pick.randrange(0, 90), pick.randrange(0, 90)), pick.choice([1, 2, 4, 8]), pick.choice([1, 1, 3, 4])
        need = size[1] * ((size[0] * colors * bits + 7) // 8)
        args = (pick.randbytes(max(0, need - pick.choice([0, 0, 0, 1, 9]))), size, bits, colors, pick.random() < 0.5)
        differ += answer(old, args) != answer(new, args)
    print(json.dumps({"python": sys.version.replace("\n", " "), "inputs": int(count), "different": differ}))


def speed(path):
    """One version alone in a process, so that the compiler of PyPy sees nothing else. The middle of the last 15 of 25 rounds."""
    function, _ = load(path)
    pick = random.Random(7)
    for width, height, bits, colors in SHAPES:
        data = pick.randbytes(height * ((width * colors * bits + 7) // 8))
        loops, took = max(1, 200_000 // max(20, width * height * colors)), []
        for _ in range(25):
            start = time.perf_counter()
            for _ in range(loops):
                function(data, (width, height), bits, colors, True)
            took.append((time.perf_counter() - start) / loops * 1e6)
        print(json.dumps([[width, height, bits, colors], sorted(took[10:])[7]]))


if __name__ == "__main__":
    {"same": same, "speed": speed}[sys.argv[1]](*sys.argv[2:])
