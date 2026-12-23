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
        # Reuse dead locals rather than increasing the frame's storage.
        observed_piece_count = 0
        for rows in observed:
            observed_piece_count += (
                1 if rows.observation_count < 1 else rows.observation_count
            )
        quality = quality / observed_piece_count
    else:
        quality = 50.0
    return QualitySummary(quality=quality, coverage=coverage)
