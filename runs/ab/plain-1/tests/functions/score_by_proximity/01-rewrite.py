def _first_at_least(values: list[float], bound: float) -> int:
    low = 0
    high = len(values)
    while low < high:
        middle = (low + high) // 2
        if values[middle] < bound:
            low = middle + 1
        else:
            high = middle
    return low


def score_by_proximity(pieces: list[Piece], reports: list[Report], radius: float) -> list[ScoreRow]:
    """Follows SEGMENT_QUALITY_SQL: weight every report within the radius of each piece."""
    exp = math.exp
    cos = math.cos
    radians = math.radians
    hypot = math.hypot
    by_latitude = sorted(
        [
            (report.latitude, index)
            for index, report in enumerate(reports)
            if report.latitude == report.latitude
        ]
    )
    latitudes = [item[0] for item in by_latitude]
    order = [item[1] for item in by_latitude]
    # A little wider than the radius, so rounding never drops a report that the exact test keeps.
    reach = radius / 111_320 * 1.000001 + 1e-9
    rows: list[ScoreRow] = []
    for piece in pieces:
        points = piece["points"]
        first = points[0]
        last = points[-1]
        latitude = (first[0] + last[0]) / 2
        longitude = (first[1] + last[1]) / 2
        quality_sum = 0.0
        confidence_sum = 0.0
        weight_sum = 0.0
        count = 0
        low = _first_at_least(latitudes, latitude - reach)
        high = low
        limit = latitude + reach
        size = len(latitudes)
        while high < size and latitudes[high] <= limit:
            high += 1
        for index in sorted(order[low:high]):
            report = reports[index]
            report_latitude = report.latitude
            distance = hypot(
                (latitude - report_latitude) * 111_320,
                (longitude - report.longitude)
                * (111_320 * cos(radians((report_latitude + latitude) / 2))),
            )
            if distance <= radius:
                confidence = report.confidence
                weight = (
                    confidence * exp(-distance / radius) * exp(-report.age_seconds / 15552000.0)
                )
                quality_sum += report.road_quality * weight
                confidence_sum += confidence * weight
                weight_sum += weight
                count += 1
        rows.append(
            ScoreRow(
                ordinal=piece["ordinal"],
                road_quality=quality_sum / weight_sum if weight_sum != 0 else None,
                observation_count=count,
                confidence=confidence_sum / weight_sum if weight_sum != 0 else None,
            )
        )
    return rows
