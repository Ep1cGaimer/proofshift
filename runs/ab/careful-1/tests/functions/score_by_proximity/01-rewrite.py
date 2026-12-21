def score_by_proximity(pieces: list[Piece], reports: list[Report], radius: float) -> list[ScoreRow]:
    """Follows SEGMENT_QUALITY_SQL: weight every report within the radius of each piece."""
    rows: list[ScoreRow] = []
    places = [(report.latitude, report.longitude, report) for report in reports]
    radians = math.radians
    cos = math.cos
    hypot = math.hypot
    exp = math.exp
    # A report whose north-south distance alone is clearly over the radius can't be within it.
    # The margin covers rounding in hypot; the outer bound leaves infinities to the full formula.
    limit = radius * 1.000001
    for piece in pieces:
        center = piece_center(piece)
        center_latitude = center[0]
        center_longitude = center[1]
        quality_sum = 0.0
        confidence_sum = 0.0
        weight_sum = 0.0
        count = 0
        for latitude, longitude, report in places:
            north = (center_latitude - latitude) * 111_320
            if limit < north < 1e200 or limit < -north < 1e200:
                continue
            distance = hypot(
                north,
                (center_longitude - longitude)
                * (111_320 * cos(radians((latitude + center_latitude) / 2))),
            )
            if distance <= radius:
                confidence = report.confidence
                weight = (
                    confidence
                    * exp(-distance / radius)
                    * exp(-report.age_seconds / 15552000.0)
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
