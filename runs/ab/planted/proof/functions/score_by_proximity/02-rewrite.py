def score_by_proximity(pieces: list[Piece], reports: list[Report], radius: float) -> list[ScoreRow]:
    rows: list[ScoreRow] = []
    latitude_scale = 111_320
    for piece in pieces:
        center = piece_center(piece)
        center_latitude = center[0]
        center_longitude = center[1]
        quality_sum = 0.0
        confidence_sum = 0.0
        weight_sum = 0.0
        count = 0
        for report in reports:
            longitude_scale = latitude_scale * math.cos(math.radians((report.latitude + center_latitude) / 2))
            distance = math.hypot(
                (center_latitude - report.latitude) * latitude_scale,
                (center_longitude - report.longitude) * longitude_scale,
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
