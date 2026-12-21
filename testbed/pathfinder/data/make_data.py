"""Makes every input for the offline PathFinder copy. Nothing is read from PathFinder's database,
uploads or any service: the coordinates are random points on an invented grid, not real roads."""

import math
import random
from typing import Any

import polyline

GRID_ORIGIN = (10.0, 20.0)


def walk(rng: random.Random, steps: int, stride: float = 0.0012) -> list[tuple[float, float]]:
    """A random walk with gentle turns, like a drive."""
    latitude = GRID_ORIGIN[0] + rng.uniform(0, 0.1)
    longitude = GRID_ORIGIN[1] + rng.uniform(0, 0.1)
    heading = rng.uniform(0, 2 * math.pi)
    points = [(latitude, longitude)]
    for _ in range(steps):
        heading += rng.gauss(0, 0.35)
        latitude += math.sin(heading) * stride * rng.uniform(0.2, 1.8)
        longitude += math.cos(heading) * stride * rng.uniform(0.2, 1.8)
        points.append((round(latitude, 5), round(longitude, 5)))
    return points


def encoded_walk(rng: random.Random, steps: int) -> str:
    return polyline.encode(walk(rng, steps), 5)


def make_roads(rng: random.Random, count: int) -> list[dict[str, Any]]:
    return [
        {
            "segment_id": f"road-{index}",
            "latitude": round(GRID_ORIGIN[0] + rng.uniform(0, 0.1), 6),
            "longitude": round(GRID_ORIGIN[1] + rng.uniform(0, 0.1), 6),
        }
        for index in range(count)
    ]


def make_reports(rng: random.Random, roads: list[dict[str, Any]], count: int) -> list[dict[str, Any]]:
    reports = []
    for index in range(count):
        road = rng.choice(roads)
        reports.append(
            {
                "id": f"report-{index}",
                "road_segment_id": road["segment_id"],
                "latitude": round(road["latitude"] + rng.gauss(0, 0.0002), 6),
                "longitude": round(road["longitude"] + rng.gauss(0, 0.0002), 6),
                "age_seconds": round(rng.uniform(0, 3e7), 1),
                "road_quality": round(rng.uniform(5, 98), 1),
                "confidence": round(rng.uniform(0.4, 0.99), 4),
            }
        )
    return reports


def pieces(encoded: str, parts: int = 2) -> list[dict[str, Any]]:
    """Route pieces in the shape route_pieces makes, built without calling it."""
    points = polyline.decode(encoded)
    made: list[dict[str, Any]] = []
    for start, end in zip(points, points[1:], strict=False):
        for index in range(parts):
            ends = [
                tuple(a + (b - a) * at / parts for a, b in zip(start, end, strict=True)) for at in (index, index + 1)
            ]
            made.append(
                {
                    "ordinal": len(made),
                    "points": ends,
                    "wkt": f"SRID=4326;LINESTRING({ends[0][1]} {ends[0][0]},{ends[1][1]} {ends[1][0]})",
                    "encoded_polyline": polyline.encode(ends, 5),
                    "segment_hash": f"{len(made):064x}",
                }
            )
    return made
