"""ADDED for the offline copy, not PathFinder code.

PathFinder does this work inside PostGIS. These functions follow its SQL step by step, so the copy
runs with no database. A speedup here says nothing about PathFinder's real queries, which use
database indexes. Two simplifications: a road or a piece is reduced to its centre point, and
distance is PathFinder's own planar formula instead of PostGIS geography distance.
"""

import math

from models import Piece, Report, Road, ScoreRow
from routing import distance_meters


def piece_center(piece: Piece) -> tuple[float, float]:
    first = piece["points"][0]
    last = piece["points"][-1]
    return ((first[0] + last[0]) / 2, (first[1] + last[1]) / 2)


def score_by_proximity(pieces: list[Piece], reports: list[Report], radius: float) -> list[ScoreRow]:
    """Follows SEGMENT_QUALITY_SQL: weight every report within the radius of each piece."""
    rows: list[ScoreRow] = []
    for piece in pieces:
        center = piece_center(piece)
        quality_sum = 0.0
        confidence_sum = 0.0
        weight_sum = 0.0
        count = 0
        for report in reports:
            distance = distance_meters((report.latitude, report.longitude), center)
            if distance <= radius:
                weight = (
                    report.confidence
                    * math.exp(-distance / radius)
                    * math.exp(-report.age_seconds / 15552000.0)
                )
                quality_sum += report.road_quality * weight
                confidence_sum += report.confidence * weight
                weight_sum += weight
                count += 1
        rows.append(
            ScoreRow(
                ordinal=piece["ordinal"],
                road_quality=quality_sum / weight_sum if weight_sum != 0 else None,
                observation_count=count,
                confidence=confidence_sum / weight_sum if weight_sum != 0 else None,
            )
        )
    return rows


def score_by_road(road_ids: list[str], reports: list[Report]) -> list[ScoreRow]:
    """Follows the join in OSM_SEGMENT_QUALITY_SQL: each piece already has its matched road."""
    rows: list[ScoreRow] = []
    ordinal = 0
    for road_id in road_ids:
        matches = [report for report in reports if report.road_segment_id == road_id]
        weight_sum = 0.0
        quality_sum = 0.0
        for report in matches:
            quality_sum += report.road_quality * report.confidence
            weight_sum += report.confidence
        rows.append(
            ScoreRow(
                ordinal=ordinal,
                road_quality=quality_sum / weight_sum if weight_sum != 0 else None,
                observation_count=len(matches),
                confidence=weight_sum / len(matches) if len(matches) > 0 else None,
            )
        )
        ordinal += 1
    return rows


def match_roads(pieces: list[Piece], roads: list[Road], radius: float) -> list[str]:
    """Follows the lateral join in OSM_SEGMENT_QUALITY_SQL: nearest road within the radius."""
    matched: list[str] = []
    for piece in pieces:
        best_id = ""
        best_distance = radius
        for road in roads:
            distance = distance_meters((road.latitude, road.longitude), piece_center(piece))
            if distance < best_distance:
                best_distance = distance
                best_id = road.segment_id
        matched.append(best_id)
    return matched
