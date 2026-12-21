def merge_segments(pieces: list[Piece], score_rows: list[ScoreRow]) -> list[RoadQualitySegment]:
    rows = {row.ordinal: row for row in score_rows}
    closed: list[tuple[str, list[tuple[float, float]], float, float, int, int]] = []
    band = ""
    points: list[tuple[float, float]] = []
    weighted_quality = 0.0
    weighted_confidence = 0.0
    total_weight = 0
    observations = 0
    for piece in pieces:
        row = rows.get(piece["ordinal"])
        next_band = "unknown"
        value = 0.0
        confidence = 0.0
        count = 0
        if row is not None:
            count = row.observation_count
            if row.confidence is not None:
                confidence = row.confidence
            quality = row.road_quality
            if quality is not None:
                value = quality or 0.0
                if quality < 30:
                    next_band = "critical"
                elif quality < 50:
                    next_band = "poor"
                elif quality < 70:
                    next_band = "fair"
                elif quality < 85:
                    next_band = "good"
                else:
                    next_band = "excellent"
        weight = count if count > 1 else 1
        if band == next_band:
            points.append(piece["points"][-1])
            weighted_quality += value * weight
            weighted_confidence += confidence * weight
            total_weight += weight
            observations += count
        else:
            if band != "":
                closed.append((band, points, weighted_quality, weighted_confidence, total_weight, observations))
            band = next_band
            points = list(piece["points"])
            weighted_quality = value * weight
            weighted_confidence = confidence * weight
            total_weight = weight
            observations = count
    if band != "":
        closed.append((band, points, weighted_quality, weighted_confidence, total_weight, observations))
    return [
        RoadQualitySegment(
            encoded_polyline=polyline.encode(item[1], 5),
            road_quality=(round(item[2] / item[4], 1) if item[0] != "unknown" else None),
            observation_count=item[5],
            confidence=round(item[3] / item[4], 3),
            status="observed" if item[0] != "unknown" else "unknown",
        )
        for item in closed
    ]
