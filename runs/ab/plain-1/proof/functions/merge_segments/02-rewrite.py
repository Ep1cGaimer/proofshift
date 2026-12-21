def merge_segments(pieces: list[Piece], score_rows: list[ScoreRow]) -> list[RoadQualitySegment]:
    rows = {row.ordinal: row for row in score_rows}
    merged: list[tuple[str, list[tuple[float, float]], float, float, int, int]] = []
    current = ""
    points: list[tuple[float, float]] = []
    weighted_quality = 0.0
    weighted_confidence = 0.0
    weight = 0
    observations = 0
    for piece in pieces:
        row = rows.get(piece["ordinal"])
        count = 0
        quality: float | None = None
        confidence = 0.0
        band = "unknown"
        if row is not None:
            count = row.observation_count or 0
            if row.confidence is not None:
                confidence = row.confidence
            quality = row.road_quality
            if quality is not None:
                if quality < 30:
                    band = "critical"
                elif quality < 50:
                    band = "poor"
                elif quality < 70:
                    band = "fair"
                elif quality < 85:
                    band = "good"
                else:
                    band = "excellent"
        factor = count if count > 1 else 1
        if band == current:
            points.append(piece["points"][-1])
            weighted_quality += (quality or 0) * factor
            weighted_confidence += confidence * factor
            weight += factor
            observations += count
        else:
            if current != "":
                merged.append(
                    (current, points, weighted_quality, weighted_confidence, weight, observations)
                )
            current = band
            points = list(piece["points"])
            weighted_quality = (quality or 0) * factor
            weighted_confidence = confidence * factor
            weight = factor
            observations = count
    if current != "":
        merged.append(
            (current, points, weighted_quality, weighted_confidence, weight, observations)
        )
    return [
        RoadQualitySegment(
            encoded_polyline=polyline.encode(item[1], 5),
            road_quality=round(item[2] / item[4], 1) if item[0] != "unknown" else None,
            observation_count=item[5],
            confidence=round(item[3] / item[4], 3),
            status="observed" if item[0] != "unknown" else "unknown",
        )
        for item in merged
    ]
