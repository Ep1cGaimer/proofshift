def _quality_terms_and_weights(observed):
    index = 0
    for segment in observed:
        quality = segment.road_quality or 0
        count = segment.observation_count
        weight = 1 if count < 1 else count
        term = quality * weight
        observed[index] = weight
        index += 1
        yield term


def summarize_quality(
    pieces: list[Piece], rows: list[ScoreRow], quality_segments: list[RoadQualitySegment]
) -> QualitySummary:
    observed = [segment for segment in quality_segments if segment.status == "observed"]
    observed_piece_count = sum(1 for row in rows if int(row.observation_count or 0) > 0)
    coverage = observed_piece_count / len(pieces)
    quality = (
        sum(_quality_terms_and_weights(observed)) / sum(observed)
        if observed
        else 50.0
    )
    return QualitySummary(quality=quality, coverage=coverage)
