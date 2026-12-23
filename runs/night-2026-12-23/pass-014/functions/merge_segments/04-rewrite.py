def merge_segments(pieces: list[Piece], score_rows: list[ScoreRow]) -> list[RoadQualitySegment]:
    rows = {int(row.ordinal): row for row in score_rows}
    if not pieces:
        return []

    merged = []
    for piece in pieces:
        row = rows.get(piece["ordinal"])
        count = int(row.observation_count or 0) if row else 0
        quality = float(row.road_quality) if row and row.road_quality is not None else None
        confidence = float(row.confidence) if row and row.confidence is not None else 0.0
        band = quality_band(quality)
        weight = count if count > 1 else 1
        if merged and merged[-1][0] == band:
            current = merged[-1]
            current[1].append(piece["points"][-1])
            current[2] += (quality or 0) * weight
            current[3] += confidence * weight
            current[4] += weight
            current[5] += count
            continue
        merged.append(
            [
                band,
                list(piece["points"]),
                (quality or 0) * weight,
                confidence * weight,
                weight,
                count,
            ]
        )
    return [
        RoadQualitySegment(
            encoded_polyline=polyline.encode(points, 5),
            road_quality=(
                round(weighted_quality / weight, 1)
                if band != "unknown"
                else None
            ),
            observation_count=count,
            confidence=round(weighted_confidence / weight, 3),
            status="observed" if band != "unknown" else "unknown",
        )
        for band, points, weighted_quality, weighted_confidence, weight, count in merged
    ]
