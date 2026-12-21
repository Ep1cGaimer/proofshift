def score_by_road(road_ids: list[str], reports: list[Report]) -> list[ScoreRow]:
    """Follows the join in OSM_SEGMENT_QUALITY_SQL: each piece already has its matched road."""
    totals = {}
    for report in reports:
        entry = totals.get(report.road_segment_id)
        if entry is None:
            entry = totals[report.road_segment_id] = [0.0, 0.0, 0]
        confidence = report.confidence
        entry[0] += report.road_quality * confidence
        entry[1] += confidence
        entry[2] += 1
    scores = {
        road_id: (
            quality_sum / weight_sum if weight_sum != 0 else None,
            count,
            weight_sum / count,
        )
        for road_id, (quality_sum, weight_sum, count) in totals.items()
    }
    missing = (None, 0, None)
    find = scores.get
    return [
        ScoreRow(ordinal, *find(road_id, missing)) for ordinal, road_id in enumerate(road_ids)
    ]
