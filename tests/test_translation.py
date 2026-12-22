"""Real code, the shared form and Lean's own evaluation must give the same answers."""

import pytest

from nightlemma import checks
from nightlemma.conformance import compare
from nightlemma.project import Runner

TARGETS = ["route_pieces", "merge_segments", "summarize_quality", "route_chunks", "latency_summary", "score_by_proximity",
           "score_by_road", "match_roads", "nearbyFeatures", "routeFeatures", "selectedBounds"]  # fmt: skip


@pytest.mark.parametrize("target", TARGETS)
def test_every_target_means_the_same_in_lean(project, target, tmp_path):
    text = next(s["text"] for s in project.sources(target) if s["name"] == project.targets[target]["file"])
    with Runner(project, target, tmp_path) as runner:
        cases = [runner.encode(c) for c in project.cases().golden(target)]
        check = checks.translation(runner, target, text, cases[-8:], tmp_path)
    assert check.ok, check.message


# One small function for each group of language features, with inputs that reach its corners.
FEATURES = {
    "integer division and remainder": ("def f(a: int, b: int) -> tuple[int, int]:\n    return (a // b, a % b)\n", "[[a, b] for a in range(-7, 8) for b in range(-3, 4)]"),
    "true division": ("def f(a: int, b: int) -> float:\n    return a / b\n", "[[a, b] for a in (-7, 0, 1, 10**17) for b in (-3, 0, 7)]"),
    "negative positions": ("def f(xs: list[int], i: int) -> int:\n    return xs[i]\n", "[[[1, 2, 3][:n], i] for n in range(4) for i in range(-4, 4)]"),
    "slices": ("def f(xs: list[int], a: int, b: int) -> list[int]:\n    return xs[a:b]\n", "[[[1, 2, 3, 4], a, b] for a in range(-6, 7) for b in range(-6, 7)]"),
    "range with a step": ("def f(a: int, b: int, s: int) -> list[int]:\n    return [i for i in range(a, b, s)]\n", "[[a, b, s] for a in (-3, 0, 5) for b in (-4, 0, 6) for s in (-2, -1, 0, 1, 3)]"),
    "float order and max": ("def f(a: float, b: float) -> tuple[float, float, bool, bool]:\n    return (max(a, b), min(a, b), a < b, a == b)\n", "[[a, b] for a in (0.0, -0.0, 1.5, float('nan'), float('inf')) for b in (0.0, -0.0, 2.0, float('nan'), float('-inf'))]"),
    "sum of floats": ("def f(xs: list[float]) -> float:\n    return sum(xs)\n", "[[[0.1] * n] for n in range(1, 12)]"),
    "loop of floats": ("def f(xs: list[float]) -> float:\n    t = 0.0\n    for x in xs:\n        t += x\n    return t\n", "[[[0.1] * n] for n in range(12)]"),
    "break, continue and return": (
        "def f(xs: list[int]) -> int:\n    t = 0\n    for x in xs:\n        if x < 0:\n            continue\n        if x == 9:\n            break\n        if x == 7:\n            return -1\n        t += x\n    return t\n",
        "[[[1, -2, 3]], [[1, 9, 5]], [[7, 9]], [[]], [[9]], [[4, 7]]]",
    ),
    "dictionaries": (
        "def f(ks: list[str]) -> list[tuple[str, int]]:\n    d: dict[str, int] = {}\n    for k in ks:\n        d[k] = d.get(k, 0) + 1\n    return [(k, v) for k, v in d.items()]\n",
        "[[list('abca')], [[]], [list('zzz')], [['', 'é', '']]]",
    ),
    "a missing key": ("def f(k: str) -> int:\n    d: dict[str, int] = {'a': 1}\n    return d[k]\n", "[['a'], ['b']]"),
    "text": ("def f(a: str, n: int, x: float) -> str:\n    return f'{a}:{n}:{x:.3f}|' + ','.join(sorted([a, 'm', 'é']))\n", "[['q', -3, 2.0005], ['', 0, -0.0], ['é\"', 7, 1e16]]"),
    "rounding": ("def f(x: float) -> tuple[int, float]:\n    return (round(x), round(x, 1))\n", "[[x] for x in (0.5, 1.5, 2.5, -0.5, 0.25, 0.35, 1e15 + 0.5)]"),
    "raise": ("def f(n: int) -> int:\n    if n == 0:\n        raise ZeroDivisionError('zero')\n    if n == 1:\n        raise ValueError(f'bad {n}')\n    if n == 2:\n        raise KeyError\n    return n\n", "[[n] for n in range(4)]"),
    "defaults and keywords": ("def g(a: int, b: int = -2, c: bool = True) -> int:\n    return a * b if c else a\n\n\ndef f(n: int = 3) -> tuple[int, int, int]:\n    return (g(n), g(n, 5), g(n, c=False))\n", "[[n] for n in (-1, 0, 4)]"),
    "repeated lists": ("def f(n: int, xs: list[int]) -> tuple[list[int], list[int]]:\n    return ([7] * n, xs * n)\n", "[[n, xs] for n in (-1, 0, 1, 3) for xs in ([], [1, 2])]"),
    "equality of lists": ("def f(a: list[int], b: list[int]) -> tuple[bool, bool, bool]:\n    return (a == b, a != [], a == [1, 2])\n", "[[a, b] for a in ([], [1], [1, 2]) for b in ([], [1], [2, 1], [1, 2])]"),
    "in a list": ("def f(xs: list[int], x: int) -> tuple[bool, bool, bool]:\n    return (x in xs, x not in xs, x in (1, 2))\n", "[[xs, x] for xs in ([], [1], [3, 2]) for x in range(4)]"),
    "backwards": ("def f(xs: list[int]) -> tuple[list[int], list[int]]:\n    return (xs[::-1], [x for x in reversed(xs)])\n", "[[[]], [[1]], [[1, 2, 3]]]"),
    "sorting whole numbers": ("def f(xs: list[int]) -> tuple[list[int], list[int]]:\n    return (sorted(xs), sorted(xs, reverse=True))\n", "[[[]], [[3, -1, 3, 0]], [[1, 2]]]"),
    "any and all": ("def f(xs: list[int], k: int) -> tuple[bool, bool, bool, bool]:\n    return (any(xs), all(xs), any(x > k for x in xs), all(x % 2 == 0 for x in xs if x > 0))\n", "[[xs, k] for xs in ([], [0], [0, 3], [2, 4], [-1, -3]) for k in (-2, 2, 9)]"),
    "any stops at the first hit": ("def f(xs: list[int]) -> tuple[bool, bool]:\n    return (any(6 // x > 2 for x in xs), all(6 // x > 2 for x in xs))\n", "[[xs] for xs in ([], [1, 0], [0, 1], [9, 0], [1, 2], [9], [1, 9, 0])]"),
    "pop": ("def f(xs: list[int], n: int) -> tuple[int, list[int]]:\n    a = list(xs)\n    t = 0\n    for _ in range(n):\n        x = a.pop()\n        t = t * 10 + x\n    if n == 1:\n        a.pop()\n    return (t, a)\n", "[[xs, n] for xs in ([], [1], [1, 2, 3]) for n in range(4)]"),
    "adding to a list in place": ("def f(xs: list[int], n: int) -> list[int]:\n    a = [0]\n    for i in range(n):\n        a += xs\n        a += [i]\n    return a\n", "[[xs, n] for xs in ([], [1, 2]) for n in range(3)]"),
    "swapping": ("def f(xs: list[int], i: int, j: int) -> list[int]:\n    a = list(xs)\n    a[i], a[j] = a[j], a[i]\n    return a\n", "[[[1, 2, 3], i, j] for i in range(-4, 4) for j in range(-1, 4)]"),
    "powers and shifts": ("def f(n: int) -> tuple[int, int, int, int, int]:\n    return (n**0, n**3, n >> 2, n << 3, n & 7)\n", "[[n] for n in range(-10, 11)]"),
    "divmod": ("def f(a: int, b: int) -> tuple[int, int]:\n    q, r = divmod(a, b)\n    return (q, r)\n", "[[a, b] for a in range(-5, 6) for b in (-3, 0, 2)]"),
    "sum with a start": ("def f(xs: list[int], s: int) -> int:\n    return sum(xs, s) + sum((x * x for x in xs), 1)\n", "[[xs, s] for xs in ([], [1, -2]) for s in (0, 5)]"),
    "one value, two names": ("def f(n: int) -> tuple[int, int]:\n    a = b = n + 1\n    a += 5\n    return (a, b)\n", "[[1], [-3]]"),
    "the left side fails first": ("def f(xs: list[int], n: int) -> bool:\n    return xs[n] > 3 // n\n", "[[xs, n] for xs in ([], [0, 2]) for n in (-1, 0, 1, 2)]"),
    "a check that gives nothing back": ("def check(xs: list[int], n: int) -> None:\n    if n == 5:\n        return\n    for x in xs:\n        if x > n:\n            raise ValueError('too big')\n\n\ndef f(xs: list[int], n: int) -> int:\n    check(xs, n)\n    return n * 2\n", "[[xs, n] for xs in ([], [1], [1, 7]) for n in (0, 3, 5, 9)]"),
    "an error text that can fail": ("def f(xs: list[int], n: int) -> int:\n    if n > 1:\n        raise ValueError(f'{n} and {xs[n]} and {6 // xs[0]}')\n    return n\n", "[[xs, n] for xs in ([], [0, 1, 2], [3], [2, 2, 2]) for n in range(4)]"),
    "changing a copy made by a helper": ("def copy(xs: list[int]) -> list[int]:\n    out: list[int] = []\n    for x in xs:\n        out.append(x)\n    return out\n\n\ndef f(xs: list[int], n: int) -> tuple[list[int], list[int]]:\n    a = copy(xs)\n    a.insert(0, n)\n    return (a, copy(xs))\n", "[[[], 1], [[3, 4], 0]]"),
    "a loop variable with an earlier name": ("def f(xs: list[int], n: int) -> tuple[int, list[int]]:\n    a = n\n    out: list[int] = []\n    for a in xs:\n        a += a\n        if a > 9:\n            break\n        out.append(a)\n    for a in out:\n        a = a + 1\n        n += a\n    return (n + a, out)\n", "[[xs, n] for xs in ([], [1], [2, 1, 7, 3]) for n in (0, 5)]"),
    "length of a text": ("def f(s: str) -> int:\n    return len(s)\n", "[[''], ['ab'], ['é漢😀']]"),
    "an empty list with no hint": ("def f(xs: list[int], n: int) -> list[list[int]]:\n    out = []\n    row = []\n    for x in xs:\n        row = row + [x]\n        out.append(row)\n    if n:\n        out = []\n    return out\n", "[[xs, n] for xs in ([], [1, 2]) for n in range(2)]"),
    "enumerate from a start": ("def f(xs: list[str], n: int) -> list[tuple[int, str]]:\n    return [(i, x) for i, x in enumerate(xs, n)] + [(i, x) for i, x in enumerate(xs, start=5)]\n", "[[xs, n] for xs in ([], ['a', 'b']) for n in (-1, 0, 7)]"),
    "the text of an error": ("def f(xs: list[int]) -> int:\n    if len(xs) != 1:\n        raise ValueError('want 1, got {}'.format(len(xs)))\n    return xs[0]\n", "[[[]], [[4]], [[4, 5]]]"),
    "while": ("def f(a: int, b: int) -> tuple[int, int]:\n    n = 0\n    while b:\n        a, b = b, a % b\n        n += 1\n        if n == 5:\n            break\n    return (a, n)\n", "[[a, b] for a in (-12, 0, 18, 987) for b in (0, 5, -8, 610)]"),
    "while True": ("def f(n: int) -> int:\n    k = 0\n    while True:\n        k += 1\n        if k % 2:\n            continue\n        if k * k > n:\n            return k\n", "[[n] for n in (-1, 0, 3, 50)]"),
    "a test that can fail": ("def f(xs: list[int], i: int) -> int:\n    while xs[i] != 0:\n        i += 1\n    return i\n", "[[xs, i] for xs in ([], [0], [1, 2, 0], [1, 2]) for i in range(-2, 3)]"),
    "loops inside while": ("def f(n: int) -> list[int]:\n    out: list[int] = []\n    while n > 0:\n        for i in range(n):\n            if i == 2:\n                break\n            out.append(i)\n        while n % 3:\n            n -= 1\n        n -= 1\n    return out\n", "[[n] for n in range(12)]"),
    "recursion": ("def f(n: int, k: int) -> int:\n    if k == 0 or n == k:\n        return 1\n    if n < k:\n        raise ValueError\n    return f(n - 1, k) + f(n - 1, k - 1)\n", "[[n, k] for n in range(7) for k in range(6)]"),
    "recursion over lists": ("def g(xs: list[int]) -> list[int]:\n    if len(xs) < 2:\n        return xs\n    m = len(xs) // 2\n    a, b = g(xs[:m]), g(xs[m:])\n    return b + a\n\n\ndef f(xs: list[int]) -> list[int]:\n    return g(xs) + g([])\n", "[[list(range(n))] for n in range(9)]"),
    "for with else": ("def f(xs: list[int], y: int) -> int:\n    t = 0\n    for k in range(3):\n        for x in xs:\n            if x == y + k:\n                break\n        else:\n            t += 10\n            continue\n        t += 1\n    return t\n", "[[xs, y] for xs in ([], [1, 2], [5]) for y in range(6)]"),
    "powers and shifts by a variable": ("def f(a: int, n: int) -> tuple[int, int]:\n    return (a << n, a >> n)\n", "[[a, n] for a in (-9, 0, 5) for n in range(-2, 5)]"),
    "a variable power": ("def f(a: int, n: int) -> int:\n    return a**n + 1\n", "[[a, n] for a in (-3, 0, 2) for n in range(5)]"),
    "insert, pop(0), reverse, sort": ("def f(xs: list[int], i: int) -> tuple[list[int], list[int], int]:\n    a = list(xs)\n    a.insert(i, 9)\n    a.insert(0, 8)\n    b = list(a)\n    b.reverse()\n    y = b.pop(0)\n    b.sort()\n    if i == 3:\n        a = a[:0]\n        y = a.pop(0)\n    return (a, b, y)\n", "[[xs, i] for xs in ([], [3, 1, 2]) for i in range(-3, 5)]"),
    "map": ("def g(x: int) -> int:\n    return x * x\n\n\ndef f(xs: list[int]) -> tuple[list[int], int]:\n    return (list(map(g, xs)), sum(map(abs, xs)))\n", "[[[]], [[1, -2]]]"),
    "a parameter replaced by a copy": ("def f(xs: list[int], rows: list[list[int]]) -> tuple[list[int], list[list[int]]]:\n    xs = list(xs)\n    xs.append(4)\n    rows, n = [list(r) for r in rows], len(rows)\n    for i in range(n):\n        rows[i].append(n)\n    return (xs, rows)\n", "[[[], []], [[1], [[2], []]]]"),
    "a list taken apart": ("def f(xs: list[int]) -> int:\n    a, b, c = xs\n    return a * 100 + b * 10 + c\n", "[[list(range(1, n + 1))] for n in range(5)]"),
    "rows that are replaced whole": ("def f(n: int) -> list[list[int]]:\n    b: list[list[int]] = [[0]] * n\n    for i in range(1, n):\n        b[i] = b[i - 1] + [i]\n    return b\n", "[[n] for n in range(-1, 5)]"),
    "optional values": ("def f(x: float | None, y: int | None) -> float:\n    if x is None:\n        return -1.0\n    return x + (y or 0)\n", "[[None, None], [0.5, None], [0.5, 0], [0.5, 3]]"),
}


@pytest.mark.parametrize("name", FEATURES)
def test_a_language_feature_means_the_same_in_lean(small, tmp_path, name):
    source, cases = FEATURES[name]
    project = small(source, cases=cases)
    with Runner(project, "f", tmp_path) as runner:
        wire = [runner.encode(c) for c in project.cases().golden("f")]
        problems, _, _ = compare(runner, "old", runner.module, wire)
        assert not problems
        check = checks.translation(runner, "f", source, wire, tmp_path)
    assert check.ok, check.message


def test_the_check_notices_a_model_that_is_off(small, tmp_path):
    """sum([]) is the integer 0, not 0.0. The model says float, and the check must see the difference."""
    source = "def f(xs: list[float]) -> float:\n    return sum(xs)\n"
    project = small(source, cases="[[[]]]")
    with Runner(project, "f", tmp_path) as runner:
        check = checks.translation(runner, "f", source, [runner.encode([[]])], tmp_path)
    assert not check.ok
    assert "breaks its type" in check.message
