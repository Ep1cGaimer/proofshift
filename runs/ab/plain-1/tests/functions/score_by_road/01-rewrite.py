def score_by_road(road_ids: list[str], reports: list[Report]) -> list[ScoreRow]:
    """Follows the join in OSM_SEGMENT_QUALITY_SQL: each piece already has its matched road."""
    groups: dict[str, list[Report]] = {}
    for report in reports:
        road_id = report.road_segment_id
        group = groups.get(road_id)
        if group is None:
            groups[road_id] = [report]
        else:
            group.append(report)
    scores: dict[str, tuple[float | None, int, float | None]] = {}
    rows: list[ScoreRow] = []
    for ordinal, road_id in enumerate(road_ids):
        score = scores.get(road_id)
        if score is None:
            matches = groups.get(road_id, [])
            weight_sum = 0.0
            quality_sum = 0.0
            for report in matches:
                confidence = report.confidence
                quality_sum += report.road_quality * confidence
                weight_sum += confidence
            score = scores[road_id] = (
                quality_sum / weight_sum if weight_sum != 0 else None,
                len(matches),
                weight_sum / len(matches) if matches else None,
            )
        rows.append(
            ScoreRow(
                ordinal=ordinal,
                road_quality=score[0],
                observation_count=score[1],
                confidence=score[2],
            )
        )
    return rows
