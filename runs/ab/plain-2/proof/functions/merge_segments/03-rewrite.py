def merge_segments(pieces: list[Piece], score_rows: list[ScoreRow]) -> list[RoadQualitySegment]:
    rows = {row.ordinal: row for row in score_rows}
    runs: list[tuple[str, list[tuple[float, float]], float, float, int, int]] = []
    last_band = ""
    points: list[tuple[float, float]] = []
    quality_sum = 0.0
    confidence_sum = 0.0
    weight_sum = 0
    count_sum = 0
    for piece in pieces:
        row = rows.get(piece["ordinal"])
        count = 0
        quality: float | None = None
        confidence = 0.0
        if row is not None:
            count = row.observation_count
            quality = row.road_quality
            row_confidence = row.confidence
            if row_confidence is not None:
                confidence = row_confidence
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
        weight = count if count > 1 else 1
        if band == last_band:
            points.append(piece["points"][-1])
            quality_sum += (quality or 0) * weight
            confidence_sum += confidence * weight
            weight_sum += weight
            count_sum += count
        else:
            if last_band != "":
                runs.append((last_band, points, quality_sum, confidence_sum, weight_sum, count_sum))
            last_band = band
            points = piece["points"][:]
            quality_sum = (quality or 0) * weight
            confidence_sum = confidence * weight
            weight_sum = weight
            count_sum = count
    if last_band != "":
        runs.append((last_band, points, quality_sum, confidence_sum, weight_sum, count_sum))
    return [
        RoadQualitySegment(
            encoded_polyline=polyline.encode(run_points, 5),
            road_quality=round(quality_total / weight_total, 1) if band != "unknown" else None,
            observation_count=count_total,
            confidence=round(confidence_total / weight_total, 3),
            status="observed" if band != "unknown" else "unknown",
        )
        for band, run_points, quality_total, confidence_total, weight_total, count_total in runs
    ]
