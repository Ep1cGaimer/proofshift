def score_by_proximity(pieces: list[Piece], reports: list[Report], radius: float) -> list[ScoreRow]:
    """Follows SEGMENT_QUALITY_SQL: weight every report within the radius of each piece."""
    rows: list[ScoreRow] = []
    latitude_scale = 111_320
    located = [(report.latitude, report.longitude, report) for report in reports]
    for piece in pieces:
        center_latitude, center_longitude = piece_center(piece)
        quality_sum = 0.0
        confidence_sum = 0.0
        weight_sum = 0.0
        count = 0
        for latitude, longitude, report in located:
            longitude_scale = latitude_scale * math.cos(math.radians((latitude + center_latitude) / 2))
            distance = math.hypot(
                (center_latitude - latitude) * latitude_scale,
                (center_longitude - longitude) * longitude_scale,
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
