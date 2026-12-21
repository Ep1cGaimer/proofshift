def score_by_road(road_ids: list[str], reports: list[Report]) -> list[ScoreRow]:
    groups: dict[str, list[Report]] = {}
    for report in reports:
        if report.road_segment_id:
            groups.setdefault(report.road_segment_id, []).append(report)
    rows: list[ScoreRow] = []
    ordinal = 0
    for road_id in road_ids:
        matches = groups.get(road_id, [])
        weight_sum = 0.0
        quality_sum = 0.0
        for report in matches:
            quality_sum += report.road_quality * report.confidence
            weight_sum += report.confidence
        rows.append(
            ScoreRow(
                ordinal=ordinal,
                road_quality=quality_sum / weight_sum if weight_sum != 0 else None,
                observation_count=len(matches),
                confidence=weight_sum / len(matches) if len(matches) > 0 else None,
            )
        )
        ordinal += 1
    return rows
