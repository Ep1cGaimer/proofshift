"""What the kept changes do to a real job: factoring and dividing whole-number polynomials with SymPy, on the three copies in turn.

    workload.py [ROUNDS]
"""

import json
import os
import statistics
import subprocess
import sys

from setup import HOME, PYTHON

JOB = """
import json, random, time
from sympy import Poly, factor_list, gcd, resultant, symbols, GF
from sympy.core.cache import clear_cache
x = symbols("x")
rng = random.Random(4)
def poly(n, size, **k):
    return Poly([rng.randint(1, size)] + [rng.randint(-size, size) for _ in range(n)], x, **k)
small = [(poly(4, 9), poly(5, 9), poly(3, 9)) for _ in range(60)]
large = [(poly(14, 10**6), poly(12, 10**6), poly(9, 10**6)) for _ in range(25)]
mod = [(poly(24, 100, modulus=101), poly(17, 100, modulus=101)) for _ in range(40)]
def factor(): [factor_list(a * b * c) for a, b, c in small]
def divide(): [[gcd(a * b, a * c) for a, b, c in large + small] for _ in range(20)]
def results(): [[resultant(a, b) for a, b, _ in small] for _ in range(20)]
def multiply(): [(a * b * c, (a * b).div(a), a.diff(x) * b - c * a) for _ in range(12) for a, b, c in small + large]
def finite(): [(a.gcd(b), (a * b).factor_list()) for a, b in mod]
out = {}
for job in (factor, divide, results, multiply, finite):
    job(); clear_cache()
    start = time.perf_counter(); job(); out[job.__name__] = time.perf_counter() - start
print(json.dumps(out))
"""


def main(rounds: int) -> None:
    taken: dict[str, dict[str, list[float]]] = {t: {} for t in ("start", "tests", "proof")}
    for number in range(rounds):
        for t in (list(taken), list(taken)[::-1])[number % 2]:
            env = {**os.environ, "PYTHONPATH": str(HOME / "trees" / f"sympy-{t}"), "PYTHONHASHSEED": "0", "PYTHONDONTWRITEBYTECODE": "1"}
            for job, s in json.loads(subprocess.run([PYTHON, "-c", JOB], env=env, capture_output=True, text=True, check=True).stdout).items():  # noqa: S603
                taken[t].setdefault(job, []).append(s)
    for job in taken["start"]:
        base = statistics.median(taken["start"][job])
        print(f"{job:9} {base:.2f} s", *(f"{t}: {base / statistics.median(taken[t][job]):.2f}x" for t in ("tests", "proof")))
    total = {t: sum(statistics.median(v) for v in jobs.values()) for t, jobs in taken.items()}
    print(f"all       {total['start']:.2f} s", *(f"{t}: {total['start'] / total[t]:.2f}x" for t in ("tests", "proof")))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
