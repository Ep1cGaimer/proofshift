def summarize_quality(
    pieces: list[Piece], rows: list[ScoreRow], quality_segments: list[RoadQualitySegment]
) -> QualitySummary:
    observed_piece_count = 0
    for row in rows:
        count = row.observation_count
        if count and int(count) > 0:
            observed_piece_count += 1
    coverage = observed_piece_count / len(pieces)
    weighted: list[float] = []
    total_weight = 0
    for segment in quality_segments:
        if segment.status == "observed":
            weight = segment.observation_count
            if weight < 1:
                weight = 1
            weighted.append((segment.road_quality or 0) * weight)
            total_weight += weight
    quality = sum(weighted) / total_weight if weighted else 50.0
    return QualitySummary(quality=quality, coverage=coverage)
