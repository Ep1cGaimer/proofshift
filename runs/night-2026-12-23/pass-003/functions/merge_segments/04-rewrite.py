def merge_segments(pieces: list[Piece], score_rows: list[ScoreRow]) -> list[RoadQualitySegment]:
    rows = {int(row.ordinal): row for row in score_rows}
    merged = []
    previous_band = None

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
        if previous_band == band:
            points.append(piece["points"][-1])
            weighted_quality += (quality or 0) * weight
            weighted_confidence += confidence * weight
            total_weight += weight
            observation_count += count
            continue

        if previous_band is not None:
            merged.append(
                (
                    previous_band,
                    points,
                    weighted_quality,
                    weighted_confidence,
                    total_weight,
                    observation_count,
                )
            )

        points = list(piece["points"])
        weighted_quality = (quality or 0) * weight
        weighted_confidence = confidence * weight
        total_weight = weight
        observation_count = count
        previous_band = band

    if previous_band is not None:
        merged.append(
            (
                previous_band,
                points,
                weighted_quality,
                weighted_confidence,
                total_weight,
                observation_count,
            )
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
