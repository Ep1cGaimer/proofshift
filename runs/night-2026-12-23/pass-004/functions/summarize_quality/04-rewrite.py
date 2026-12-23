def summarize_quality(
    pieces: list[Piece], rows: list[ScoreRow], quality_segments: list[RoadQualitySegment]
) -> QualitySummary:
    observed = [segment for segment in quality_segments if segment.status == "observed"]
    coverage = 0
    for quality in rows:
        if int(quality.observation_count or 0) > 0:
            coverage += 1
    coverage = coverage / len(pieces)
    quality = (
        sum(
            (segment.road_quality or 0)
            * (1 if segment.observation_count < 1 else segment.observation_count)
            for segment in observed
        )
        / sum(
            1 if segment.observation_count < 1 else segment.observation_count
            for segment in observed
        )
        if observed
        else 50.0
    )
    return QualitySummary(quality=quality, coverage=coverage)
