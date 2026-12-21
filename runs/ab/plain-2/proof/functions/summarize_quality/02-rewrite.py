def summarize_quality(
    pieces: list[Piece], rows: list[ScoreRow], quality_segments: list[RoadQualitySegment]
) -> QualitySummary:
    observed_piece_count = 0
    for row in rows:
        if row.observation_count > 0:
            observed_piece_count += 1
    coverage = observed_piece_count / len(pieces)
    weights: list[int] = []
    products: list[float] = []
    for segment in quality_segments:
        if segment.status == "observed":
            weight = max(segment.observation_count, 1)
            weights.append(weight)
            products.append((segment.road_quality or 0) * weight)
    quality = sum(products) / sum(weights) if weights else 50.0
    return QualitySummary(quality=quality, coverage=coverage)
