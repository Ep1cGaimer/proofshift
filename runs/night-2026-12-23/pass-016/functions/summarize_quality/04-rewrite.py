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
        quality = sum(
            (segment.road_quality or 0)
            * (1 if segment.observation_count < 1 else segment.observation_count)
            for segment in observed
        )
        weight = 0
        for segment in observed:
            weight += 1 if segment.observation_count < 1 else segment.observation_count
        quality /= weight
    else:
        quality = 50.0

    return QualitySummary(quality=quality, coverage=coverage)
