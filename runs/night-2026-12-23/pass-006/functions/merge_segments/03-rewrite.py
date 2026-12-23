def merge_segments(pieces: list[Piece], score_rows: list[ScoreRow]) -> list[RoadQualitySegment]:
    rows = {int(row.ordinal): row for row in score_rows}
    merged: list[Merged] = []
    for piece in pieces:
        row = rows.get(piece["ordinal"])
        count = int(row.observation_count or 0) if row else 0
        quality = float(row.road_quality) if row and row.road_quality is not None else None
        confidence = float(row.confidence) if row and row.confidence is not None else 0.0
        band = quality_band(quality)
        weight = count if count > 1 else 1
        if merged:
            item = merged[-1]
            if item["band"] == band:
                item["points"].append(piece["points"][-1])
                item["weighted_quality"] += (quality or 0) * weight
                item["weighted_confidence"] += confidence * weight
                item["weight"] += weight
                item["observation_count"] += count
                continue
        merged.append(
            {
                "band": band,
                "points": list(piece["points"]),
                "weighted_quality": (quality or 0) * weight,
                "weighted_confidence": confidence * weight,
                "weight": weight,
                "observation_count": count,
            }
        )
    return [
        RoadQualitySegment(
            encoded_polyline=polyline.encode(item["points"], 5),
            road_quality=(
                round(item["weighted_quality"] / item["weight"], 1)
                if item["band"] != "unknown"
                else None
            ),
            observation_count=item["observation_count"],
            confidence=round(item["weighted_confidence"] / item["weight"], 3),
            status="observed" if item["band"] != "unknown" else "unknown",
        )
        for item in merged
    ]
