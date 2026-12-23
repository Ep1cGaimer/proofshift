def _quality_terms(segments):
    for segments in segments:
        quality = segments.road_quality or 0
        segments = segments.observation_count
        yield quality * (1 if segments < 1 else segments)


def _quality_weights(segments):
    for segments in segments:
        segments = segments.observation_count
        yield 1 if segments < 1 else segments


def summarize_quality(
    pieces: list[Piece], rows: list[ScoreRow], quality_segments: list[RoadQualitySegment]
) -> QualitySummary:
    observed = [segment for segment in quality_segments if segment.status == "observed"]
    observed_piece_count = sum(1 for row in rows if int(row.observation_count or 0) > 0)
    coverage = observed_piece_count / len(pieces)
    quality = (
        sum(_quality_terms(observed)) / sum(_quality_weights(observed))
        if observed
        else 50.0
    )
    return QualitySummary(quality=quality, coverage=coverage)
