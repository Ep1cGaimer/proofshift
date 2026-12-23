def score_by_road(road_ids: list[str], reports: list[Report]) -> list[ScoreRow]:
    """Follows the join in OSM_SEGMENT_QUALITY_SQL: each piece already has its matched road."""
    rows: list[ScoreRow] = []
    for road_id in road_ids:
        matches = [report for report in reports if report.road_segment_id == road_id]
        weight_sum = 0.0
        quality_sum = 0.0
        for report in matches:
            quality_sum += report.road_quality * report.confidence
            weight_sum += report.confidence
        count = len(matches)
        rows.append(
            ScoreRow(
                ordinal=len(rows),
                road_quality=quality_sum / weight_sum if weight_sum != 0 else None,
                observation_count=count,
                confidence=weight_sum / count if count else None,
            )
        )
    return rows
