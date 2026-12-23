def summarize_quality(
    pieces: list[Piece], rows: list[ScoreRow], quality_segments: list[RoadQualitySegment]
) -> QualitySummary:
    observed = [segment for segment in quality_segments if segment.status == "observed"]

    observed_piece_count = 0
    for row in rows:
        if int(row.observation_count or 0) > 0:
            observed_piece_count += 1
    coverage = observed_piece_count / len(pieces)

    if observed:
        numerator = sum(
            (segment.road_quality or 0)
            * (1 if segment.observation_count < 1 else segment.observation_count)
            for segment in observed
        )
        denominator = 0
        for segment in observed:
            count = segment.observation_count
            denominator += 1 if count < 1 else count
        quality = numerator / denominator
    else:
        quality = 50.0

    return QualitySummary(quality=quality, coverage=coverage)
