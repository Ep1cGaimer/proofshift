def summarize_quality(
    pieces: list[Piece], rows: list[ScoreRow], quality_segments: list[RoadQualitySegment]
) -> QualitySummary:
    observed = [segment for segment in quality_segments if segment.status == "observed"]
    observed_piece_count = 0
    for coverage in rows:
        if int(coverage.observation_count or 0) > 0:
            observed_piece_count += 1
    coverage = observed_piece_count / len(pieces)
    return QualitySummary(
        quality=(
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
        ),
        coverage=coverage,
    )
