def summarize_quality(
    pieces: list[Piece], rows: list[ScoreRow], quality_segments: list[RoadQualitySegment]
) -> QualitySummary:
    observed = [segment for segment in quality_segments if segment.status == "observed"]
    observed_piece_count = sum(1 for row in rows if int(row.observation_count or 0) > 0)
    coverage = observed_piece_count / len(pieces)
    if observed:
        quality = sum(
            (segment.road_quality or 0)
            * (1 if segment.observation_count < 1 else segment.observation_count)
            for segment in observed
        )
        weight_sum = 0
        for segment in observed:
            count = segment.observation_count
            weight_sum += 1 if count < 1 else count
        quality /= weight_sum
    else:
        quality = 50.0
    return QualitySummary(quality=quality, coverage=coverage)
