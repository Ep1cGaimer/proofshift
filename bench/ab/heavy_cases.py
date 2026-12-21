"""Inputs for the judge of the A/B test. Neither arm runs this file or sees a result from it.

Values are drawn from the functions' types, not from realistic data:
- ordinary: small and medium inputs with everyday numbers, empty lists, repeated keys, missing values, and
  numbers that sit exactly on a limit such as 30 or 85
- exotic: the same, mixed with NaN, infinities, negative zero and very large or tiny numbers
"""

from __future__ import annotations

import math
import random
from typing import Any

import polyline

LIMITS = [0.0, 1.0, 29.999999999999996, 30.0, 50.0, 69.99, 70.0, 84.99999999999999, 85.0, 100.0]
PLAIN = [0.1, 0.2, 0.30000000000000004, 0.7, 3.0, 12.5, 49.95, 60.0, 1e-9, 12345.678, -4.0, -0.35, 1e6]
EXOTIC = [float("nan"), float("inf"), float("-inf"), -0.0, 1.7976931348623157e308, -1.7976931348623157e308, 5e-324, 1e16, 9007199254740993.0]
PLACES = [(10.0, 20.0), (10.001, 20.0), (10.0, 20.001), (10.0005, 20.0005), (-33.0, 151.0), (0.0, 0.0)]
ROADS = ["road-1", "road-2", "road-3", "road-9", ""]


class Draw:
    def __init__(self, rng: random.Random, exotic: bool, structs: dict[str, Any]) -> None:
        self.rng = rng
        self.exotic = exotic
        self.structs = structs
        self.places = len(PLACES)

    def number(self) -> float:
        if self.exotic and self.rng.random() < 0.25:
            return self.rng.choice(EXOTIC)
        pick = self.rng.random()
        return self.rng.choice(LIMITS) if pick < 0.3 else self.rng.choice(PLAIN) if pick < 0.6 else round(self.rng.uniform(-5, 110), self.rng.randint(0, 6))

    def size(self) -> int:
        return self.rng.choice([0, 0, 1, 1, 2, 2, 3, 4, 5, 7, 12])

    def text(self, name: str) -> str:
        if "encoded" in name:
            rng = self.rng
            points = [
                rng.choice(PLACES[: self.places]) if rng.random() < 0.4 else (round(rng.uniform(9.99, 10.02), 5), round(rng.uniform(19.99, 20.02), 5))
                for _ in range(self.size())
            ]
            return polyline.encode(points, 5) if rng.random() < 0.95 else rng.choice(["_", "abc", "??", "~~~~"])
        if "road" in name:
            return self.rng.choice(ROADS)
        if name in ("status", "band"):
            return self.rng.choice(["observed", "unknown", "critical", "good", ""])
        return self.rng.choice(["route-0", "route-1", "route-2", "", "é"])

    def value(self, t: Any, name: str) -> Any:
        rng = self.rng
        if t == "float":
            return self.number()
        if t == "int":
            return rng.choice([0, 0, 1, 1, 2, 3, 4, 5, 40, -1])
        if t == "bool":
            return rng.random() < 0.5
        if t == "str":
            return self.text(name)
        if t[0] == "opt":
            return None if rng.random() < 0.35 else self.value(t[1], name)
        if t[0] == "list":
            count = self.size() or (1 if name == "points" and rng.random() < 0.95 else 0)
            items = [self.value(t[1], name) for _ in range(count)]
            return items + rng.sample(items, min(len(items), 2)) if rng.random() < 0.2 else items
        if t[0] == "tuple":
            if t[1:] == ["float", "float"] and rng.random() < 0.8:
                return rng.choice(PLACES)
            return tuple(self.value(p, name) for p in t[1:])
        if t[0] == "dict":
            return list(dict((self.value(t[1], name), self.value(t[2], name)) for _ in range(self.size())).items())
        return {f: self.value(ft, f) for f, ft in self.structs[t[1]]}


def distance(place: dict[str, Any], points: list[Any]) -> float:
    """PathFinder's planar distance from a report or road to the middle of a piece."""
    middle = ((points[0][0] + points[-1][0]) / 2, (points[0][1] + points[-1][1]) / 2)
    mean = math.radians((place["latitude"] + middle[0]) / 2)
    try:
        return math.hypot((middle[0] - place["latitude"]) * 111_320, (middle[1] - place["longitude"]) * (111_320 * math.cos(mean)))
    except ValueError:
        return 1.0


def draw(rng: random.Random, exotic: bool, structs: dict[str, Any], params: list[list[Any]]) -> list[Any]:
    """One set of arguments."""
    source = Draw(rng, exotic, structs)
    names = [name for name, _ in params]
    if "target_meters" in names:
        # A tiny target splits a long road into billions of pieces, so stay close and above 20 metres.
        source.places = 4
        limits = [0.0, -4.0, 20.0, 30.0, 75.0, 200.0, 1e6] + (EXOTIC[:6] if exotic else [])
        return [source.text("encoded"), rng.choice(limits)]
    args = [source.value(t, name) for name, t in params]
    # Limits are where slips hide, so the radius is often exactly one of the distances.
    if "radius" in names and rng.random() < 0.4:
        others = args[names.index("reports" if "reports" in names else "roads")]
        pieces = [p for p in args[names.index("pieces")] if p["points"]]
        if others and pieces:
            args[names.index("radius")] = distance(rng.choice(others), rng.choice(pieces)["points"])
    # Rows usually belong to the pieces they come with.
    if "pieces" in names and rng.random() < 0.7:
        for index, piece in enumerate(args[names.index("pieces")]):
            piece["ordinal"] = index
        for name in ("rows", "score_rows"):
            if name in names:
                for index, row in enumerate(args[names.index(name)]):
                    row["ordinal"] = index
    return args
