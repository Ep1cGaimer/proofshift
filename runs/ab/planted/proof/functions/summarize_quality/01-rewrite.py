def summarize_quality(
    pieces: list[Piece], rows: list[ScoreRow], quality_segments: list[RoadQualitySegment]
) -> QualitySummary:
    observed_piece_count = 0
    for row in rows:
        if row.observation_count != 0:
            observed_piece_count += 1
    coverage = observed_piece_count / len(pieces)
    values: list[float] = []
    total = 0
    for segment in quality_segments:
        if segment.status == "observed":
            weight = segment.observation_count if segment.observation_count > 1 else 1
            quality = segment.road_quality
            values.append((quality if quality is not None else 0.0) * weight)
            total += weight
    return QualitySummary(quality=sum(values) / total if total > 0 else 50.0, coverage=coverage)
