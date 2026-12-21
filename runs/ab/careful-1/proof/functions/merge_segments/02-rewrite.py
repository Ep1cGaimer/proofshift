def encode_value(coord: int) -> str:
    coord = coord << 1 if coord >= 0 else ~(coord << 1)
    if coord < 32:
        return chr(coord + 63)
    if coord < 1024:
        return chr((coord & 31) + 95) + chr((coord >> 5) + 63)
    text = ""
    for _ in range((coord.bit_length() - 1) // 5):
        text += chr((coord & 31) + 95)
        coord >>= 5
    return text + chr(coord + 63)


def encode_points(points: list[tuple[float, float]]) -> str:
    if not points:
        return polyline.encode(points, 5)
    floor = math.floor
    fabs = math.fabs
    parts: list[str] = []
    last_latitude = 0
    last_longitude = 0
    for point in points:
        scaled = point[0] * 100000
        latitude = floor(fabs(scaled) + 0.5)
        if scaled < 0:
            latitude = -latitude
        scaled = point[1] * 100000
        longitude = floor(fabs(scaled) + 0.5)
        if scaled < 0:
            longitude = -longitude
        parts.append(encode_value(latitude - last_latitude))
        parts.append(encode_value(longitude - last_longitude))
        last_latitude = latitude
        last_longitude = longitude
    return "".join(parts)


def merge_segments(pieces: list[Piece], score_rows: list[ScoreRow]) -> list[RoadQualitySegment]:
    rows = {int(row.ordinal): row for row in score_rows}
    find = rows.get
    merged: list[tuple[str, list[tuple[float, float]], float, float, int, int]] = []
    current_band = ""
    points: list[tuple[float, float]] = []
    weighted_quality = 0.0
    weighted_confidence = 0.0
    total_weight = 0
    observations = 0
    for piece in pieces:
        row = find(piece["ordinal"])
        count = 0
        quality = None
        confidence = 0.0
        if row:
            count = int(row.observation_count or 0)
            if row.road_quality is not None:
                quality = float(row.road_quality)
            if row.confidence is not None:
                confidence = float(row.confidence)
        weight = count if count > 1 else 1
        if quality is None:
            band = "unknown"
        elif quality < 30:
            band = "critical"
        elif quality < 50:
            band = "poor"
        elif quality < 70:
            band = "fair"
        elif quality < 85:
            band = "good"
        else:
            band = "excellent"
        if band == current_band:
            points.append(piece["points"][-1])
            weighted_quality += (quality or 0) * weight
            weighted_confidence += confidence * weight
            total_weight += weight
            observations += count
            continue
        if current_band:
            merged.append(
                (current_band, points, weighted_quality, weighted_confidence, total_weight, observations)
            )
        current_band = band
        points = list(piece["points"])
        weighted_quality = (quality or 0) * weight
        weighted_confidence = confidence * weight
        total_weight = weight
        observations = count
    if current_band:
        merged.append(
            (current_band, points, weighted_quality, weighted_confidence, total_weight, observations)
        )
    return [
        RoadQualitySegment(
            encoded_polyline=encode_points(line),
            road_quality=round(quality_total / weight, 1) if band != "unknown" else None,
            observation_count=count,
            confidence=round(confidence_total / weight, 3),
            status="observed" if band != "unknown" else "unknown",
        )
        for band, line, quality_total, confidence_total, weight, count in merged
    ]
