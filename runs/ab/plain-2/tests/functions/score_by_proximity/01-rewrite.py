def score_by_proximity(pieces: list[Piece], reports: list[Report], radius: float) -> list[ScoreRow]:
    """Follows SEGMENT_QUALITY_SQL: weight every report within the radius of each piece."""
    rows: list[ScoreRow] = []
    radians = math.radians
    cos = math.cos
    hypot = math.hypot
    exp = math.exp
    located = [(report.latitude, report.longitude, report) for report in reports]
    # Slightly wider than the radius, so rounding can never drop a report that is in range.
    margin = abs(radius) / 111_320 * 1.000001 + 1e-9
    for piece in pieces:
        center_lat, center_lng = piece_center(piece)
        low = center_lat - margin
        high = center_lat + margin
        quality_sum = 0.0
        confidence_sum = 0.0
        weight_sum = 0.0
        count = 0
        for latitude, longitude, report in [item for item in located if low <= item[0] <= high]:
            distance = hypot(
                (center_lat - latitude) * 111_320,
                (center_lng - longitude) * (111_320 * cos(radians((latitude + center_lat) / 2))),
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
