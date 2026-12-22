"""Random inputs for the C++ and Java sample functions, made from their types."""

from __future__ import annotations

import math
import random
from pathlib import Path
from typing import Any

from nightlemma.ir import MACHINE, limits
from nightlemma.project import Project

HERE = Path(__file__).parent / "samples"
FILES = {"java": "Samples.java", "cpp": "samples.hpp"}
# These use a number as a size, so huge ones would only test the memory.
SMALL = ("grid", "arrays", "vectors")


def project(language: str, root: Path | None = None) -> Project:
    """The sample project, with every function in it as a target."""
    made = Project(root or HERE / language)
    made.targets = _Any(language)
    return made


class _Any(dict[str, Any]):
    def __init__(self, language: str) -> None:
        super().__init__()
        self.language = language

    def __missing__(self, name: str) -> dict[str, str]:
        return {"name": name, "language": self.language, "file": FILES[self.language]}


def value(rng: random.Random, t: Any, structs: Any, *, small: bool = False, odd: bool = True) -> Any:
    """`odd` lets NaN and infinity in. Sorting NaN is undefined in C++, and the compiler can't show it."""
    if isinstance(t, str) and t in MACHINE:
        low, high = limits(t)
        if small:
            return rng.randint(max(low, -1), 6)
        kind = rng.random()
        if kind < 0.7:
            return max(low, rng.randint(-3, 12))
        return rng.choice([low, low + 1, high - 1, high]) if kind < 0.85 else rng.randint(low, high)
    if t == "float":
        return rng.choice([0.0, -0.0, 1.0, 2.5, -3.25, 0.1, 1e300, -1e10, 7.0, rng.uniform(-50, 50), rng.uniform(-5, 5)] + ([math.inf, math.nan] if odd else []))
    if t == "bool":
        return rng.random() < 0.5
    if t == "str":
        return rng.choice(["a", "b", "x", "", 'é"\\\n', "ab"])
    again = lambda part: value(rng, part, structs, small=small, odd=odd)  # noqa: E731
    if t[0] == "opt":
        return None if rng.random() < 0.35 else again(t[1])
    if t[0] == "list":
        return [again(t[1]) for _ in range(rng.choice([0, 1, 2, 3, 5, 8]))]
    if t[0] == "tuple":
        return tuple(again(p) for p in t[1:])
    if t[0] == "dict":
        return {again(t[1]): again(t[2]) for _ in range(rng.randint(0, 4))}
    return {f: again(ft) for f, ft in structs[t[1]]}
