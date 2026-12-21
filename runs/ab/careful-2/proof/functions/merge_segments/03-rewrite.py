def merge_segments(pieces: list[Piece], score_rows: list[ScoreRow]) -> list[RoadQualitySegment]:
    rows = {row.ordinal: row for row in score_rows}
    merged: list[tuple[str, list[tuple[float, float]], float, float, int, int]] = []
    current_band = ""
    points: list[tuple[float, float]] = []
    weighted_quality = 0.0
    weighted_confidence = 0.0
    weight = 0
    observation_count = 0
    for piece in pieces:
        row = rows.get(piece["ordinal"])
        if row is None:
            count = 0
            piece_weight = 1
            band = "unknown"
            piece_quality = 0 * 1
            piece_confidence = 0.0 * 1
        else:
            count = row.observation_count or 0
            piece_weight = count if count > 1 else 1
            quality = row.road_quality
            confidence = row.confidence
            piece_confidence = (0.0 if confidence is None else confidence) * piece_weight
            if quality is None:
                band = "unknown"
                piece_quality = 0 * piece_weight
            else:
                piece_quality = (quality or 0) * piece_weight
                band = (
                    ("critical" if quality < 30 else "poor") if quality < 50
                    else "fair" if quality < 70 else "good" if quality < 85 else "excellent"
                )
        if band == current_band:
            points.append(piece["points"][-1])
            weighted_quality += piece_quality
            weighted_confidence += piece_confidence
            weight += piece_weight
            observation_count += count
        else:
            if current_band:
                merged.append((current_band, points, weighted_quality, weighted_confidence, weight, observation_count))
            current_band = band
            points = list(piece["points"])
            weighted_quality = piece_quality
            weighted_confidence = piece_confidence
            weight = piece_weight
            observation_count = count
    if current_band:
        merged.append((current_band, points, weighted_quality, weighted_confidence, weight, observation_count))
    return [
        RoadQualitySegment(
            encoded_polyline=polyline.encode(item_points, 5),
            road_quality=round(item_quality / item_weight, 1) if band != "unknown" else None,
            observation_count=item_count,
            confidence=round(item_confidence / item_weight, 3),
            status="observed" if band != "unknown" else "unknown",
        )
        for band, item_points, item_quality, item_confidence, item_weight, item_count in merged
    ]
