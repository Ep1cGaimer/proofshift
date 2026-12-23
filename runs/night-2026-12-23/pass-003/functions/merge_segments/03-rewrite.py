def merge_segments(pieces: list[Piece], score_rows: list[ScoreRow]) -> list[RoadQualitySegment]:
    rows = {int(row.ordinal): row for row in score_rows}
    merged = []
    for piece in pieces:
        row = rows.get(piece["ordinal"])
        count = int(row.observation_count or 0) if row else 0
        quality = float(row.road_quality) if row and row.road_quality is not None else None
        confidence = float(row.confidence) if row and row.confidence is not None else 0.0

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
        if merged and merged[-1][0] == band:
            row = merged[-1]
            row[1].append(piece["points"][-1])
            row[2] += (quality or 0) * weight
            row[3] += confidence * weight
            row[4] += weight
            row[5] += count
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
            encoded_polyline=polyline.encode(item[1], 5),
            road_quality=(
                round(item[2] / item[4], 1)
                if item[0] != "unknown"
                else None
            ),
            observation_count=item[5],
            confidence=round(item[3] / item[4], 3),
            status="observed" if item[0] != "unknown" else "unknown",
        )
        for item in merged
    ]
