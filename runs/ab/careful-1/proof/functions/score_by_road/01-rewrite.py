def score_by_road(road_ids: list[str], reports: list[Report]) -> list[ScoreRow]:
    """Follows the join in OSM_SEGMENT_QUALITY_SQL: each piece already has its matched road."""
    by_road: dict[str, list[Report]] = {}
    for report in reports:
        road_id = report.road_segment_id
        if road_id in by_road:
            by_road[road_id].append(report)
        else:
            by_road[road_id] = [report]
    scores: dict[str, tuple[float | None, int, float | None]] = {}
    rows: list[ScoreRow] = []
    ordinal = 0
    for road_id in road_ids:
        if road_id not in scores:
            matches = by_road.get(road_id, [])
            count = len(matches)
            weight_sum = 0.0
            quality_sum = 0.0
            for report in matches:
                confidence = report.confidence
                quality_sum += report.road_quality * confidence
                weight_sum += confidence
            scores[road_id] = (
                quality_sum / weight_sum if weight_sum != 0 else None,
                count,
                weight_sum / count if count > 0 else None,
            )
        road_quality, observation_count, average = scores[road_id]
        rows.append(
            ScoreRow(
                ordinal=ordinal,
                road_quality=road_quality,
                observation_count=observation_count,
                confidence=average,
            )
        )
        ordinal += 1
    return rows
