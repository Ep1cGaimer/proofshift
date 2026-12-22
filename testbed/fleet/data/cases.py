"""Inputs for each target: `golden` are the regression tests, `bench` the inputs that are timed.

Everything is invented. The golden set is what a careful team would keep: realistic inputs and a
few simple edge cases such as an empty list.
"""

import random
from typing import Any


def order(rng: random.Random, number: int, road: Any) -> dict[str, Any]:
    return {"id": number, "road": road, "kg": rng.randint(1, 900)}


def draw(target: str, rng: random.Random, size: int, asked: int) -> list[Any]:
    """One realistic input. `size` is the length of the main list, `asked` that of the second one."""
    roads = max(1, size // 2)
    if target == "depot_for_orders":
        return [[order(rng, i, rng.randint(1, roads * 2)) for i in range(asked)], [{"road": rng.randint(1, roads * 2), "minutes": round(rng.uniform(1, 90), 1)} for _ in range(size)]]
    if target in ("moving_load", "movingLoad"):
        return [[rng.randint(0, 900) for _ in range(size)], max(1, asked)]
    if target in ("waits_at_ranks", "waitsAtRanks"):
        return [[round(rng.uniform(0, 45), 2) for _ in range(size)], [rng.randrange(max(1, size)) for _ in range(asked if size else 0)]]
    if target == "route_costs":
        return [[round(rng.uniform(5, 300), 1) for _ in range(size)], [round(rng.uniform(0, 12), 2) for _ in range(asked)], round(rng.uniform(0, 0.2), 3)]
    if target == "prefix_checksums":
        return [[rng.getrandbits(32) for _ in range(size)]]
    if target == "totalsByRoad":
        names = [f"road {n}" for n in range(roads)]
        return [[order(rng, i, rng.choice(names)) for i in range(size)], rng.choices(names, k=asked)]
    if target == "chargeLevels":
        return [[rng.randint(-120, 100) for _ in range(size)], rng.randint(200, 1000)]
    return [[f"stop {rng.randrange(roads)}" for _ in range(size)]]


def golden(target: str) -> list[list[Any]]:
    rng = random.Random(f"golden {target}")
    cases = [draw(target, rng, rng.randint(1, 30), rng.randint(1, 10)) for _ in range(22)]
    return [*cases, draw(target, rng, 0, 3), draw(target, rng, 1, 1), draw(target, rng, 5, 5)]


def bench(target: str) -> list[list[Any]]:
    rng = random.Random(f"bench {target}")
    size, asked = {"moving_load": (2000, 60), "movingLoad": (2000, 60), "waits_at_ranks": (1500, 20), "waitsAtRanks": (1500, 20)}.get(target, (400, 300))
    return [draw(target, rng, size, asked) for _ in range(3)]
