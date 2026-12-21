def score_by_proximity(pieces: list[Piece], reports: list[Report], radius: float) -> list[ScoreRow]:
    """Follows SEGMENT_QUALITY_SQL: weight every report within the radius of each piece."""
    rows: list[ScoreRow] = []
    if not pieces:
        return rows
    radians = math.radians
    cos = math.cos
    hypot = math.hypot
    exp = math.exp
    located = [(report.latitude, report.longitude, report) for report in reports]
    for piece in pieces:
        center_latitude, center_longitude = piece_center(piece)
        # The distance is never below its north-south part, so a report whose latitude alone is
        # clearly too far can be skipped. Huge values take the full path, where cos may raise.
        limit = (radius * 1.000001 if radius > 0 else 0.0) if located else 0.0
        quality_sum = 0.0
        confidence_sum = 0.0
        weight_sum = 0.0
        count = 0
        for latitude, longitude, report in located:
            north = (center_latitude - latitude) * 111_320
            if limit < north < 1e9 or limit < -north < 1e9:
                # Still subtract, so a missing longitude raises as before.
                center_longitude - longitude
                continue
            longitude_scale = 111_320 * cos(radians((latitude + center_latitude) / 2))
            distance = hypot(north, (center_longitude - longitude) * longitude_scale)
            if distance <= radius:
                confidence = report.confidence
                weight = (
                    confidence * exp(-distance / radius) * exp(-report.age_seconds / 15552000.0)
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
