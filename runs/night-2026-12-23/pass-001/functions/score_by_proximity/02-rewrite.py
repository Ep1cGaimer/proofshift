def score_by_proximity(pieces: list[Piece], reports: list[Report], radius: float) -> list[ScoreRow]:
    """Weight every report within the radius, preserving accumulation order."""
    rows: list[ScoreRow] = []
    for piece in pieces:
        center = piece_center(piece)
        quality_sum = 0.0
        confidence_sum = 0.0
        weight_sum = 0.0
        count = 0
        for report in reports:
            distance = (report.latitude, report.longitude)
            longitude_scale = 111_320 * math.cos(
                math.radians((distance[0] + center[0]) / 2)
            )
            distance = math.hypot(
                (center[0] - distance[0]) * 111_320,
                (center[1] - distance[1]) * longitude_scale,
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
        rows.append(
            ScoreRow(
                ordinal=piece["ordinal"],
                road_quality=quality_sum / weight_sum if weight_sum != 0 else None,
                observation_count=count,
                confidence=confidence_sum / weight_sum if weight_sum != 0 else None,
            )
        )
    return rows
