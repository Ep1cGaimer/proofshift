def score_by_proximity(pieces: list[Piece], reports: list[Report], radius: float) -> list[ScoreRow]:
    """Follows SEGMENT_QUALITY_SQL: weight every report within the radius of each piece."""
    rows: list[ScoreRow] = []
    latitude_scale = 111_320
    for piece in pieces:
        center = piece_center(piece)
        center_lat = center[0]
        center_lng = center[1]
        quality_sum = 0.0
        confidence_sum = 0.0
        weight_sum = 0.0
        count = 0
        for report in reports:
            latitude = report.latitude
            distance = math.hypot(
                (center_lat - latitude) * latitude_scale,
                (center_lng - report.longitude)
                * (latitude_scale * math.cos(math.radians((latitude + center_lat) / 2))),
            )
            if distance <= radius:
                confidence = report.confidence
                weight = (
                    confidence
                    * math.exp(-distance / radius)
                    * math.exp(-report.age_seconds / 15552000.0)
                )
                quality_sum += report.road_quality * weight
                confidence_sum += confidence * weight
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
