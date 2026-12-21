def summarize_quality(
    pieces: list[Piece], rows: list[ScoreRow], quality_segments: list[RoadQualitySegment]
) -> QualitySummary:
    observed_piece_count = len([1 for row in rows if int(row.observation_count or 0) > 0])
    coverage = observed_piece_count / len(pieces)
    weights: list[int] = []
    products: list[float] = []
    for segment in quality_segments:
        if segment.status == "observed":
            weight = segment.observation_count
            if 1 > weight:
                weight = 1
            weights.append(weight)
            products.append((segment.road_quality or 0) * weight)
    quality = sum(products) / sum(weights) if weights else 50.0
    return QualitySummary(quality=quality, coverage=coverage)
