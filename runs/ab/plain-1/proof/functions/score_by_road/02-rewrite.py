def score_by_road(road_ids: list[str], reports: list[Report]) -> list[ScoreRow]:
    """Follows the join in OSM_SEGMENT_QUALITY_SQL: each piece already has its matched road."""
    groups: dict[str, list[Report]] = {}
    for report in reports:
        groups.setdefault(report.road_segment_id, []).append(report)
    scores: dict[str, tuple[float | None, int, float | None]] = {}
    rows: list[ScoreRow] = []
    ordinal = 0
    for road_id in road_ids:
        if road_id not in scores:
            matches = groups.get(road_id, [])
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
        score = scores[road_id]
        rows.append(
            ScoreRow(
                ordinal=ordinal,
                road_quality=score[0],
                observation_count=score[1],
                confidence=score[2],
            )
        )
        ordinal += 1
    return rows
