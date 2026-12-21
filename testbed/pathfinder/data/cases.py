"""Inputs for each target: `golden` are the regression tests, `bench` the inputs that are timed.

The golden set is what a careful team would keep: about 25 realistic inputs and a few simple edge
cases such as an empty list. All of it is invented (see make_data.py).
"""

import random
from typing import Any

import make_data
from make_data import encoded_walk, make_reports, make_roads, walk


def pieces(rng: random.Random, steps: int) -> list[dict[str, Any]]:
    """Route pieces as route_pieces would make them, from the real function."""
    return make_data.pieces(encoded_walk(rng, steps))


def rows(rng: random.Random, count: int) -> list[dict[str, Any]]:
    made = []
    for ordinal in range(count):
        seen = rng.random() < 0.7
        made.append(
            {
                "ordinal": ordinal,
                "road_quality": round(rng.uniform(5, 98), 2) if seen else None,
                "observation_count": rng.randint(1, 40) if seen else 0,
                "confidence": round(rng.uniform(0.3, 0.99), 4) if seen else None,
            }
        )
    return made


def segments(rng: random.Random, count: int, steps: int = 6) -> list[dict[str, Any]]:
    made = []
    for _ in range(count):
        seen = rng.random() < 0.75
        made.append(
            {
                "encoded_polyline": encoded_walk(rng, steps),
                "road_quality": round(rng.uniform(5, 98), 1) if seen else None,
                "observation_count": rng.randint(1, 60) if seen else 0,
                "confidence": round(rng.uniform(0.3, 0.99), 3) if seen else 0.0,
                "status": "observed" if seen else "unknown",
            }
        )
    return made


def routes(rng: random.Random, count: int, parts: int) -> list[dict[str, Any]]:
    return [
        {
            "id": f"route-{i}",
            "summary": f"Via road {rng.randint(1, 90)}",
            "encoded_polyline": encoded_walk(rng, 12),
            "distance_meters": float(rng.randint(500, 40000)),
            "duration_seconds": float(rng.randint(60, 5000)),
            "road_quality": round(rng.uniform(5, 98), 1),
            "quality_coverage": round(rng.random(), 3),
            "pathfinder_score": round(rng.uniform(5, 98), 1),
            "quality_segments": segments(rng, parts),
            "is_recommended": i == 0,
        }
        for i in range(count)
    ]


def proximity(rng: random.Random, steps: int, count: int) -> list[Any]:
    """Reports spread along a route, so that some are near each piece and most are not."""
    parts = pieces(rng, steps)
    reports = make_reports(rng, make_roads(rng, 20), count)
    for report in reports:
        latitude, longitude = rng.choice(parts)["points"][0]
        report["latitude"] = round(latitude + rng.gauss(0, 0.0008), 6)
        report["longitude"] = round(longitude + rng.gauss(0, 0.0008), 6)
    return [parts, reports, rng.choice([25.0, 60.0, 120.0])]


def by_road(rng: random.Random, asked: int, roads: int, count: int) -> list[Any]:
    known = make_roads(rng, roads)
    return [[rng.choice(known)["segment_id"] for _ in range(asked)], make_reports(rng, known, count)]


def matching(rng: random.Random, steps: int, roads: int) -> list[Any]:
    return [pieces(rng, steps), make_roads(rng, roads), rng.choice([300.0, 1500.0, 1e9])]


def golden(target: str) -> list[list[Any]]:
    rng = random.Random(f"golden {target}")
    size = lambda low, high: rng.randint(low, high)  # noqa: E731
    make: dict[str, tuple[Any, list[list[Any]]]] = {
        "route_pieces": (lambda: [encoded_walk(rng, size(2, 25)), rng.choice([30.0, 75.0, 200.0])], [["", 75.0]]),
        "merge_segments": (
            lambda: (lambda p: [p, rows(rng, len(p))])(pieces(rng, size(1, 12))),
            [[[], []], [pieces(rng, 3), []]],
        ),
        "summarize_quality": (
            lambda: (lambda p: [p, rows(rng, len(p)), segments(rng, size(1, 9), 3)])(pieces(rng, size(1, 6))),
            [[pieces(rng, 1), [], []], [[], [], []]],
        ),
        "route_chunks": (lambda: [f"route {size(1, 99)}", encoded_walk(rng, size(1, 60)), size(1, 12)], [["empty", "", 5]]),
        "latency_summary": (lambda: [[round(rng.lognormvariate(4, 0.6), 3) for _ in range(size(1, 80))]], [[[]], [[5.0]]]),
        "score_by_proximity": (lambda: proximity(rng, size(1, 6), size(5, 40)), [[[], [], 60.0], [pieces(rng, 2), [], 60.0]]),
        "score_by_road": (lambda: by_road(rng, size(1, 12), size(1, 8), size(1, 40)), [[[], []], [["road-1", "road-1"], []]]),
        "match_roads": (lambda: matching(rng, size(1, 6), size(1, 20)), [[[], [], 100.0], [pieces(rng, 2), [], 100.0]]),
        "nearbyFeatures": (lambda: [segments(rng, size(1, 12))], [[[]]]),
        "routeFeatures": (lambda: (lambda r: [r, rng.choice(r)["id"]])(routes(rng, size(1, 4), size(0, 5))), [[[], None], [routes(rng, 2, 0), None]]),
        "selectedBounds": (lambda: [encoded_walk(rng, size(1, 60))], [[""]]),
    }
    draw, edges = make[target]
    return [draw() for _ in range(25)] + edges


def bench(target: str) -> list[list[Any]]:
    rng = random.Random(f"bench {target}")
    make: dict[str, Any] = {
        "route_pieces": lambda: [encoded_walk(rng, 250), 40.0],
        "merge_segments": lambda: (lambda p: [p, rows(rng, len(p))])(pieces(rng, 200)),
        "summarize_quality": lambda: (lambda p: [p, rows(rng, len(p)), segments(rng, 120, 3)])(pieces(rng, 150)),
        "route_chunks": lambda: ["bench", encoded_walk(rng, 2000), 5],
        "latency_summary": lambda: [[round(rng.lognormvariate(4, 0.6), 3) for _ in range(400)]],
        "score_by_proximity": lambda: proximity(rng, 25, 300),
        "score_by_road": lambda: by_road(rng, 150, 100, 1500),
        "match_roads": lambda: matching(rng, 25, 250),
        "nearbyFeatures": lambda: [segments(rng, 300, 12)],
        "routeFeatures": lambda: [routes(rng, 6, 60), "route-1"],
        "selectedBounds": lambda: [encoded_walk(rng, 1500)],
    }
    return [make[target]() for _ in range(2)]


__all__ = ["bench", "golden", "walk"]
