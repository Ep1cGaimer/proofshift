def merge_segments(pieces: list[Piece], score_rows: list[ScoreRow]) -> list[RoadQualitySegment]:
    rows = {row.ordinal: row for row in score_rows}
    merged: list[tuple[str, list[tuple[float, float]], float, float, int, int]] = []
    current_band = ""
    points: list[tuple[float, float]] = []
    weighted_quality = 0.0
    weighted_confidence = 0.0
    total_weight = 0
    observations = 0
    for piece in pieces:
        row = rows.get(piece["ordinal"])
        count = 0
        quality: float | None = None
        confidence = 0.0
        if row:
            count = row.observation_count or 0
            quality = float(row.road_quality) if row.road_quality is not None else None
            confidence = float(row.confidence) if row.confidence is not None else 0.0
        if quality is None:
            band = "unknown"
        elif quality < 30:
            band = "critical"
        elif quality < 50:
            band = "poor"
        elif quality < 70:
            band = "fair"
        elif quality < 85:
            band = "good"
        else:
            band = "excellent"
        weight = count if count > 1 else 1
        if band == current_band:
            points.append(piece["points"][-1])
            weighted_quality += (quality or 0) * weight
            weighted_confidence += confidence * weight
            total_weight += weight
            observations += count
        else:
            if current_band != "":
                merged.append(
                    (current_band, list(points), weighted_quality, weighted_confidence, total_weight, observations)
                )
            current_band = band
            points = list(piece["points"])
            weighted_quality = (quality or 0) * weight
            weighted_confidence = confidence * weight
            total_weight = weight
            observations = count
    if current_band != "":
        merged.append(
            (current_band, list(points), weighted_quality, weighted_confidence, total_weight, observations)
        )
    return [
        RoadQualitySegment(
            encoded_polyline=polyline.encode(line, 5),
            road_quality=round(quality_total / divisor, 1) if kind != "unknown" else None,
            observation_count=seen,
            confidence=round(confidence_total / divisor, 3),
            status="observed" if kind != "unknown" else "unknown",
        )
        for kind, line, quality_total, confidence_total, divisor, seen in merged
    ]
