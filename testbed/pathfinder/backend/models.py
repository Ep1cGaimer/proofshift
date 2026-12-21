"""Data shapes for the offline PathFinder copy.

Names and fields follow PathFinder's schemas.py and types.py. PathFinder keeps some of these as
plain dicts; here they are TypedDicts with the same keys, so the adapter knows each field's type.
"""

from dataclasses import dataclass
from typing import TypedDict

from pydantic import BaseModel


class Piece(TypedDict):
    ordinal: int
    points: list[tuple[float, float]]
    wkt: str
    encoded_polyline: str
    segment_hash: str


class Merged(TypedDict):
    band: str
    points: list[tuple[float, float]]
    weighted_quality: float
    weighted_confidence: float
    weight: int
    observation_count: int


class Chunk(TypedDict):
    segment_hash: str
    encoded_polyline: str
    wkt: str
    points: list[tuple[float, float]]


@dataclass(frozen=True)
class ScoreRow:
    """One row of PathFinder's segment scoring queries."""

    ordinal: int
    road_quality: float | None
    observation_count: int
    confidence: float | None


@dataclass(frozen=True)
class Report:
    """A ready road report joined with its assessment. Always synthetic here."""

    id: str
    road_segment_id: str
    latitude: float
    longitude: float
    age_seconds: float
    road_quality: float
    confidence: float


@dataclass(frozen=True)
class Road:
    """A row of osm_road_segments, reduced to its centre point. Always synthetic here."""

    segment_id: str
    latitude: float
    longitude: float


@dataclass(frozen=True)
class CandidateRoute:
    summary: str
    encoded_polyline: str
    distance_meters: int
    duration_seconds: int


class RoadQualitySegment(BaseModel):
    encoded_polyline: str
    road_quality: float | None = None
    observation_count: int = 0
    confidence: float = 0.0
    status: str = "unknown"


@dataclass(frozen=True)
class QualitySummary:
    quality: float
    coverage: float
