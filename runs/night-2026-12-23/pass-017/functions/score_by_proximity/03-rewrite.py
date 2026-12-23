def _report_distance_meters(report: Report, center: tuple[float, float]) -> float:
    latitude = report.latitude
    longitude = report.longitude
    mean_latitude = math.radians((latitude + center[0]) / 2)
    longitude_scale = 111_320 * math.cos(mean_latitude)
    return math.hypot(
        (center[0] - latitude) * 111_320,
        (center[1] - longitude) * longitude_scale,
    )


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
            distance = _report_distance_meters(report, center)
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
