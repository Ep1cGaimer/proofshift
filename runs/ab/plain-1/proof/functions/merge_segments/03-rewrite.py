def merge_segments(pieces: list[Piece], score_rows: list[ScoreRow]) -> list[RoadQualitySegment]:
    rows = {row.ordinal: row for row in score_rows}
    merged: list[tuple[str, list[tuple[float, float]], float, float, int, int]] = []
    current = ""
    points: list[tuple[float, float]] = []
    weighted_quality = 0.0
    weighted_confidence = 0.0
    extra = 0
    observations = 0
    for piece in pieces:
        row = rows.get(piece["ordinal"])
        if row is None:
            count = 0
            confidence = 0.0
            quality: float | None = None
        else:
            count = row.observation_count
            raw = row.confidence
            confidence = raw if raw is not None else 0.0
            quality = row.road_quality
        if quality is None:
            band = "unknown"
        elif quality < 30.0:
            band = "critical"
        elif quality < 50.0:
            band = "poor"
        elif quality < 70.0:
            band = "fair"
        elif quality < 85.0:
            band = "good"
        else:
            band = "excellent"
        if band != current:
            if current != "":
                merged.append(
                    (current, points, weighted_quality, weighted_confidence, extra + observations, observations)
                )
            current = band
            points = piece["points"][:]
            observations = count
            extra = 0
            if count < 1:
                extra = 1 - count
                count = 1
            if quality is not None:
                weighted_quality = (quality or 0.0) * count
            weighted_confidence = confidence * count
        else:
            points.append(piece["points"][-1])
            observations += count
            if count < 1:
                extra += 1 - count
                count = 1
            if quality is not None:
                weighted_quality += (quality or 0.0) * count
            weighted_confidence += confidence * count
    if current != "":
        merged.append(
            (current, points, weighted_quality, weighted_confidence, extra + observations, observations)
        )
    return [
        RoadQualitySegment(
            encoded_polyline=polyline.encode(line, 5),
            road_quality=round(quality_sum / weight, 1) if name != "unknown" else None,
            observation_count=total,
            confidence=round(confidence_sum / weight, 3),
            status="observed" if name != "unknown" else "unknown",
        )
        for name, line, quality_sum, confidence_sum, weight, total in merged
    ]
