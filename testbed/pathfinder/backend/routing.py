"""PathFinder's own routing logic, copied from backend/app/services/routing.py, app/seed.py and
scripts/benchmark_geospatial.py at commit 91f6ff3. See ../CHANGES.md for every edit."""

import hashlib
import math

import polyline

from models import Chunk, Merged, Piece, QualitySummary, RoadQualitySegment, ScoreRow


def distance_meters(start: tuple[float, float], end: tuple[float, float]) -> float:
    latitude_scale = 111_320
    mean_latitude = math.radians((start[0] + end[0]) / 2)
    longitude_scale = latitude_scale * math.cos(mean_latitude)
    return math.hypot(
        (end[0] - start[0]) * latitude_scale,
        (end[1] - start[1]) * longitude_scale,
    )


def route_pieces(encoded: str, target_meters: float) -> list[Piece]:
    points = polyline.decode(encoded)
    pieces: list[Piece] = []
    ordinal = 0
    for start, end in zip(points, points[1:], strict=False):
        subdivisions = max(1, math.ceil(distance_meters(start, end) / target_meters))
        for index in range(subdivisions):
            ratio_start = index / subdivisions
            ratio_end = (index + 1) / subdivisions
            first = (
                start[0] + (end[0] - start[0]) * ratio_start,
                start[1] + (end[1] - start[1]) * ratio_start,
            )
            second = (
                start[0] + (end[0] - start[0]) * ratio_end,
                start[1] + (end[1] - start[1]) * ratio_end,
            )
            route_points = [first, second]
            wkt = f"SRID=4326;LINESTRING({first[1]} {first[0]},{second[1]} {second[0]})"
            canonical = sorted(
                (f"{first[0]:.6f},{first[1]:.6f}", f"{second[0]:.6f},{second[1]:.6f}")
            )
            pieces.append(
                {
                    "ordinal": ordinal,
                    "points": route_points,
                    "wkt": wkt,
                    "encoded_polyline": polyline.encode(route_points, 5),
                    "segment_hash": hashlib.sha256("|".join(canonical).encode()).hexdigest(),
                }
            )
            ordinal += 1
    return pieces


def quality_band(quality: float | None) -> str:
    if quality is None:
        return "unknown"
    if quality < 30:
        return "critical"
    if quality < 50:
        return "poor"
    if quality < 70:
        return "fair"
    if quality < 85:
        return "good"
    return "excellent"


def merge_segments(pieces: list[Piece], score_rows: list[ScoreRow]) -> list[RoadQualitySegment]:
    rows = {int(row.ordinal): row for row in score_rows}
    merged: list[Merged] = []
    for piece in pieces:
        row = rows.get(piece["ordinal"])
        count = int(row.observation_count or 0) if row else 0
        quality = float(row.road_quality) if row and row.road_quality is not None else None
        confidence = float(row.confidence) if row and row.confidence is not None else 0.0
        band = quality_band(quality)
        if merged and merged[-1]["band"] == band:
            merged[-1]["points"].append(piece["points"][-1])
            merged[-1]["weighted_quality"] += (quality or 0) * max(count, 1)
            merged[-1]["weighted_confidence"] += confidence * max(count, 1)
            merged[-1]["weight"] += max(count, 1)
            merged[-1]["observation_count"] += count
            continue
        merged.append(
            {
                "band": band,
                "points": list(piece["points"]),
                "weighted_quality": (quality or 0) * max(count, 1),
                "weighted_confidence": confidence * max(count, 1),
                "weight": max(count, 1),
                "observation_count": count,
            }
        )
    return [
        RoadQualitySegment(
            encoded_polyline=polyline.encode(item["points"], 5),
            road_quality=(
                round(item["weighted_quality"] / item["weight"], 1)
                if item["band"] != "unknown"
                else None
            ),
            observation_count=item["observation_count"],
            confidence=round(item["weighted_confidence"] / item["weight"], 3),
            status="observed" if item["band"] != "unknown" else "unknown",
        )
        for item in merged
    ]


def summarize_quality(
    pieces: list[Piece], rows: list[ScoreRow], quality_segments: list[RoadQualitySegment]
) -> QualitySummary:
    observed = [segment for segment in quality_segments if segment.status == "observed"]
    observed_piece_count = sum(1 for row in rows if int(row.observation_count or 0) > 0)
    coverage = observed_piece_count / len(pieces)
    quality = (
        sum((segment.road_quality or 0) * max(segment.observation_count, 1) for segment in observed)
        / sum(max(segment.observation_count, 1) for segment in observed)
        if observed
        else 50.0
    )
    return QualitySummary(quality=quality, coverage=coverage)


def route_chunks(name: str, encoded: str, edges_per_chunk: int) -> list[Chunk]:
    points = polyline.decode(encoded)
    chunks: list[Chunk] = []
    for index, start in enumerate(range(0, len(points) - 1, edges_per_chunk)):
        chunk = points[start : min(start + edges_per_chunk + 1, len(points))]
        if len(chunk) < 2:
            continue
        wkt_points = ",".join(f"{longitude} {latitude}" for latitude, longitude in chunk)
        chunks.append({
            "segment_hash": hashlib.sha256(f"demo:{name}:{index}".encode()).hexdigest(),
            "encoded_polyline": polyline.encode(chunk, 5),
            "wkt": f"SRID=4326;LINESTRING({wkt_points})",
            "points": chunk,
        })
    return chunks


def percentile(values: list[float], percent: float) -> float:
    return sorted(values)[min(len(values) - 1, round((len(values) - 1) * percent))]


def latency_summary(durations: list[float]) -> tuple[float, float]:
    return (percentile(durations, 0.95), percentile(durations, 0.99))
