def summarize_quality(
    pieces: list[Piece], rows: list[ScoreRow], quality_segments: list[RoadQualitySegment]
) -> QualitySummary:
    observed = [segment for segment in quality_segments if segment.status == "observed"]
    observed_piece_count = sum(1 for row in rows if int(row.observation_count or 0) > 0)
    coverage = observed_piece_count / len(pieces)
    quality = (
        sum(
            (segment.road_quality or 0)
            * (1 if segment.observation_count < 1 else segment.observation_count)
            for segment in observed
        )
        / sum(
            count if count >= 1 else 1
            for count in (segment.observation_count for segment in observed)
        )
        if observed
        else 50.0
    )
    return QualitySummary(quality=quality, coverage=coverage)
