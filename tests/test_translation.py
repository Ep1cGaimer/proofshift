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
