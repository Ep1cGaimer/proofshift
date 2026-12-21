def merge_segments(pieces: list[Piece], score_rows: list[ScoreRow]) -> list[RoadQualitySegment]:
    merged: list[Merged] = []
    known = len(score_rows)
    last_band = ""
    for piece in pieces:
        ordinal = piece["ordinal"]
        quality: float | None = None
        confidence = 0.0
        count = 0
        if ordinal < known:
            row = score_rows[ordinal]
            quality = row.road_quality
            count = row.observation_count
            confidence = row.confidence if row.confidence is not None else 0.0
        band = quality_band(quality)
        weight = max(count, 1)
        value = (quality if quality is not None else 0.0) * weight
        if merged and last_band == band:
            merged[-1]["points"].append(piece["points"][-1])
            merged[-1]["weighted_quality"] += value
            merged[-1]["weighted_confidence"] += confidence * weight
            merged[-1]["weight"] += weight
            merged[-1]["observation_count"] += count
            continue
        last_band = band
        merged.append(
            {
                "band": band,
                "points": list(piece["points"]),
                "weighted_quality": value,
                "weighted_confidence": confidence * weight,
                "weight": weight,
                "observation_count": count,
            }
        )
    return [
        RoadQualitySegment(
            encoded_polyline=polyline.encode(item["points"], 5),
            road_quality=(round(item["weighted_quality"] / item["weight"], 1) if item["band"] != "unknown" else None),
            observation_count=item["observation_count"],
            confidence=round(item["weighted_confidence"] / item["weight"], 3),
            status="observed" if item["band"] != "unknown" else "unknown",
        )
        for item in merged
    ]
