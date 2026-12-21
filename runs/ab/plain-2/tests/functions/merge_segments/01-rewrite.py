def _fast_encode(points):
    out = []
    add = out.append
    prev_lat = 0
    prev_lng = 0
    for point in points:
        value = point[0] * 100000
        lat = int(value + 0.5) if value >= 0 else -int(0.5 - value)
        value = point[1] * 100000
        lng = int(value + 0.5) if value >= 0 else -int(0.5 - value)
        delta = (lat - prev_lat) << 1
        if delta < 0:
            delta = ~delta
        while delta >= 32:
            add(95 + (delta & 31))
            delta >>= 5
        add(delta + 63)
        delta = (lng - prev_lng) << 1
        if delta < 0:
            delta = ~delta
        while delta >= 32:
            add(95 + (delta & 31))
            delta >>= 5
        add(delta + 63)
        prev_lat = lat
        prev_lng = lng
    return bytes(out).decode("ascii")


def merge_segments(pieces: list[Piece], score_rows: list[ScoreRow]) -> list[RoadQualitySegment]:
    rows = {int(row.ordinal): row for row in score_rows}
    find = rows.get
    merged = []
    last_band = None
    points = []
    quality_sum = 0
    confidence_sum = 0.0
    weight_sum = 0
    count_sum = 0
    for piece in pieces:
        row = find(piece["ordinal"])
        count = 0
        quality = None
        confidence = 0.0
        if row is not None:
            count = int(row.observation_count or 0)
            quality = row.road_quality
            if quality is not None:
                quality = float(quality)
            confidence = row.confidence
            confidence = float(confidence) if confidence is not None else 0.0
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
        weight = count if count > 1 else 1
        if band == last_band:
            points.append(piece["points"][-1])
            quality_sum += (quality or 0) * weight
            confidence_sum += confidence * weight
            weight_sum += weight
            count_sum += count
            continue
        if last_band is not None:
            merged.append((last_band, points, quality_sum, confidence_sum, weight_sum, count_sum))
        last_band = band
        points = list(piece["points"])
        quality_sum = (quality or 0) * weight
        confidence_sum = confidence * weight
        weight_sum = weight
        count_sum = count
    if last_band is not None:
        merged.append((last_band, points, quality_sum, confidence_sum, weight_sum, count_sum))
    return [
        RoadQualitySegment(
            encoded_polyline=_fast_encode(points) if points else polyline.encode(points, 5),
            road_quality=round(quality_sum / weight_sum, 1) if band != "unknown" else None,
            observation_count=count_sum,
            confidence=round(confidence_sum / weight_sum, 3),
            status="observed" if band != "unknown" else "unknown",
        )
        for band, points, quality_sum, confidence_sum, weight_sum, count_sum in merged
    ]
