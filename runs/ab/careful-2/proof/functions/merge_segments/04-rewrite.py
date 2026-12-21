def merge_segments(pieces: list[Piece], score_rows: list[ScoreRow]) -> list[RoadQualitySegment]:
    rows = {row.ordinal: row for row in score_rows}
    # The first entry stands for "no segment yet" and is skipped at the end.
    merged: list[tuple[str, list[tuple[float, float]], float, float, int, int]] = []
    current_band = ""
    first_points: list[tuple[float, float]] = []
    points: list[tuple[float, float]] = []
    joined = False
    weighted_quality = 0.0
    weighted_confidence = 0.0
    weight = 0
    observation_count = 0
    for piece in pieces:
        row = rows.get(piece["ordinal"])
        count = 0
        quality: float | None = None
        confidence: float | None = None
        band = "unknown"
        if row is not None:
            count = row.observation_count or 0
            quality = row.road_quality
            confidence = row.confidence
            if quality is not None:
                if quality < 30.0:
                    band = "critical"
                elif quality < 50.0:
                    band = "poor"
                elif quality < 70.0:
                    band = "fair"
                elif quality < 85.0:
                    band = "good"
                else:
                    band = "excellent"
        piece_weight = count if count > 1 else 1
        if band != current_band:
            merged.append((current_band, points if joined else first_points, weighted_quality, weighted_confidence, weight, observation_count))
            current_band = band
            first_points = piece["points"]
            joined = False
            weighted_quality = (quality or 0) * piece_weight
            weighted_confidence = (confidence if confidence is not None else 0.0) * piece_weight
            weight = piece_weight
            observation_count = count
        else:
            if joined:
                points.append(piece["points"][-1])
            else:
                points = first_points + [piece["points"][-1]]
                joined = True
            weighted_quality += (quality or 0) * piece_weight
            weighted_confidence += (confidence if confidence is not None else 0.0) * piece_weight
            weight += piece_weight
            observation_count += count
    merged.append((current_band, points if joined else first_points, weighted_quality, weighted_confidence, weight, observation_count))
    return [
        RoadQualitySegment(
            encoded_polyline=polyline.encode(item_points, 5),
            road_quality=None,
            observation_count=item_count,
            confidence=round(item_confidence / item_weight, 3),
            status="unknown",
        )
        if band == "unknown"
        else RoadQualitySegment(
            encoded_polyline=polyline.encode(item_points, 5),
            road_quality=round(item_quality / item_weight, 1),
            observation_count=item_count,
            confidence=round(item_confidence / item_weight, 3),
            status="observed",
        )
        for band, item_points, item_quality, item_confidence, item_weight, item_count in merged[1:]
    ]
