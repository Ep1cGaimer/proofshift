"""Makes every input for the offline PathFinder copy. Nothing is read from PathFinder's database,
uploads or any service: the coordinates are random points on an invented grid, not real roads."""

import math
import random
import sys
from pathlib import Path

import polyline

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "backend"))

from models import Report, Road  # noqa: E402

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


def make_roads(rng: random.Random, count: int) -> list[Road]:
    return [
        Road(f"road-{index}", round(GRID_ORIGIN[0] + rng.uniform(0, 0.1), 6), round(GRID_ORIGIN[1] + rng.uniform(0, 0.1), 6))
        for index in range(count)
    ]


def make_reports(rng: random.Random, roads: list[Road], count: int) -> list[Report]:
    reports = []
    for index in range(count):
        road = rng.choice(roads)
        reports.append(
            Report(
                id=f"report-{index}",
                road_segment_id=road.segment_id,
                latitude=round(road.latitude + rng.gauss(0, 0.0002), 6),
                longitude=round(road.longitude + rng.gauss(0, 0.0002), 6),
                age_seconds=round(rng.uniform(0, 3e7), 1),
                road_quality=round(rng.uniform(5, 98), 1),
                confidence=round(rng.uniform(0.4, 0.99), 4),
            )
        )
    return reports
