def _encode_points(points: list[tuple[float, float]]) -> str:
    output: list[str] = []
    append = output.append
    last_row = 0
    last_column = 0
    for latitude, longitude in points:
        scaled = latitude * 100000
        row = int(scaled + 0.5) if scaled >= 0 else -int(0.5 - scaled)
        scaled = longitude * 100000
        column = int(scaled + 0.5) if scaled >= 0 else -int(0.5 - scaled)
        value = (row - last_row) << 1
        if value < 0:
            value = ~value
        while value >= 32:
            append(chr((value & 31) + 95))
            value >>= 5
        append(chr(value + 63))
        value = (column - last_column) << 1
        if value < 0:
            value = ~value
        while value >= 32:
            append(chr((value & 31) + 95))
            value >>= 5
        append(chr(value + 63))
        last_row = row
        last_column = column
    return "".join(output)


def _finish_segment(
    band: int,
    points: list[tuple[float, float]],
    weighted_quality: float,
    weighted_confidence: float,
    weight: int,
    observations: int,
) -> RoadQualitySegment:
    return RoadQualitySegment(
        encoded_polyline=_encode_points(points),
        road_quality=round(weighted_quality / weight, 1) if band else None,
        observation_count=observations,
        confidence=round(weighted_confidence / weight, 3),
        status="observed" if band else "unknown",
    )


def merge_segments(pieces: list[Piece], score_rows: list[ScoreRow]) -> list[RoadQualitySegment]:
    rows = {int(row.ordinal): row for row in score_rows}
    find = rows.get
    segments: list[RoadQualitySegment] = []
    current = -1
    points: list[tuple[float, float]] = []
    weighted_quality = 0.0
    weighted_confidence = 0.0
    weight = 0
    observations = 0
    for piece in pieces:
        row = find(piece["ordinal"])
        count = 0
        quality = 0.0
        confidence = 0.0
        band = 0
        if row is not None:
            count = int(row.observation_count or 0)
            raw_quality = row.road_quality
            raw_confidence = row.confidence
            if raw_confidence is not None:
                confidence = float(raw_confidence)
            if raw_quality is not None:
                quality = float(raw_quality)
                if quality < 30:
                    band = 1
                elif quality < 50:
                    band = 2
                elif quality < 70:
                    band = 3
                elif quality < 85:
                    band = 4
                else:
                    band = 5
        factor = count if count > 1 else 1
        if band == current:
            points.append(piece["points"][-1])
            weighted_quality += (quality or 0) * factor
            weighted_confidence += confidence * factor
            weight += factor
            observations += count
            continue
        if current >= 0:
            segments.append(
                _finish_segment(
                    current, points, weighted_quality, weighted_confidence, weight, observations
                )
            )
        current = band
        points = list(piece["points"])
        weighted_quality = (quality or 0) * factor
        weighted_confidence = confidence * factor
        weight = factor
        observations = count
    if current >= 0:
        segments.append(
            _finish_segment(
                current, points, weighted_quality, weighted_confidence, weight, observations
            )
        )
    return segments
