def merge_segments(pieces: list[Piece], score_rows: list[ScoreRow]) -> list[RoadQualitySegment]:
    rows = {int(row.ordinal): row for row in score_rows}
    merged: list[tuple[str, list[tuple[float, float]], float, float, int, int]] = []
    current_band = ""
    points: list[tuple[float, float]] = []
    weighted_quality = 0.0
    weighted_confidence = 0.0
    weight = 0
    observation_count = 0
    for piece in pieces:
        row = rows.get(piece["ordinal"])
        count = int(row.observation_count or 0) if row else 0
        quality = float(row.road_quality) if row and row.road_quality is not None else None
        confidence = float(row.confidence) if row and row.confidence is not None else 0.0
        band = quality_band(quality)
        piece_weight = count if count > 1 else 1
        if band == current_band:
            points.append(piece["points"][-1])
            weighted_quality += (quality or 0) * piece_weight
            weighted_confidence += confidence * piece_weight
            weight += piece_weight
            observation_count += count
            continue
        if current_band != "":
            merged.append((current_band, points, weighted_quality, weighted_confidence, weight, observation_count))
        current_band = band
        points = list(piece["points"])
        weighted_quality = (quality or 0) * piece_weight
        weighted_confidence = confidence * piece_weight
        weight = piece_weight
        observation_count = count
    if current_band != "":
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
