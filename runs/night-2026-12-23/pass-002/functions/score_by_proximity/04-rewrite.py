def score_by_proximity(pieces: list[Piece], reports: list[Report], radius: float) -> list[ScoreRow]:
    """Follows SEGMENT_QUALITY_SQL: weight every report within the radius of each piece."""
    rows: list[ScoreRow] = []
    for piece in pieces:
        center = piece["points"][0]
        distance = piece["points"][-1]
        center = (
            (center[0] + distance[0]) / 2,
            (center[1] + distance[1]) / 2,
        )
        quality_sum = 0.0
        confidence_sum = 0.0
        weight_sum = 0.0
        count = 0
        for report in reports:
            distance = (report.latitude, report.longitude)
            weight = math.radians((distance[0] + center[0]) / 2)
            weight = 111_320 * math.cos(weight)
            distance = math.hypot(
                (center[0] - distance[0]) * 111_320,
                (center[1] - distance[1]) * weight,
            )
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
        if weight_sum != 0:
            rows.append(
                ScoreRow(
                    piece["ordinal"],
                    quality_sum / weight_sum,
                    count,
                    confidence_sum / weight_sum,
                )
            )
        else:
            rows.append(ScoreRow(piece["ordinal"], None, count, None))
    return rows
