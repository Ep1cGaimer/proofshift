def summarize_quality(
    pieces: list[Piece], rows: list[ScoreRow], quality_segments: list[RoadQualitySegment]
) -> QualitySummary:
    counts = [row.observation_count for row in rows]
    coverage = len([count for count in counts if count and count >= 1]) / len(pieces)
    weights = []
    products = []
    for segment in quality_segments:
        if segment.status == "observed":
            weight = segment.observation_count
            if weight < 1:
                weight = 1
            weights.append(weight)
            products.append((segment.road_quality or 0) * weight)
    quality = sum(products) / sum(weights) if weights else 50.0
    return QualitySummary(quality=quality, coverage=coverage)
