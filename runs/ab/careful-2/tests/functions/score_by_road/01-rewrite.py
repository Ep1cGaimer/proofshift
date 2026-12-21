def score_by_road(road_ids: list[str], reports: list[Report]) -> list[ScoreRow]:
    """Follows the join in OSM_SEGMENT_QUALITY_SQL: each piece already has its matched road."""
    rows: list[ScoreRow] = []
    if not road_ids:
        return rows
    grouped: dict[str, list[Report]] = {}
    for report in reports:
        road_id = report.road_segment_id
        if road_id in grouped:
            grouped[road_id].append(report)
        else:
            grouped[road_id] = [report]
    scores: dict[str, tuple[float | None, int, float | None]] = {}
    ordinal = 0
    for road_id in road_ids:
        if road_id not in scores:
            matches = grouped.get(road_id, [])
            weight_sum = 0.0
            quality_sum = 0.0
            for report in matches:
                quality_sum += report.road_quality * report.confidence
                weight_sum += report.confidence
            scores[road_id] = (
                quality_sum / weight_sum if weight_sum != 0 else None,
                len(matches),
                weight_sum / len(matches) if len(matches) > 0 else None,
            )
        road_quality, observation_count, confidence = scores[road_id]
        rows.append(
            ScoreRow(
                ordinal=ordinal,
                road_quality=road_quality,
                observation_count=observation_count,
                confidence=confidence,
            )
        )
        ordinal += 1
    return rows
