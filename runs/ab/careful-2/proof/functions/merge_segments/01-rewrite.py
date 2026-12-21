def encode_points(points: list[tuple[float, float]]) -> str:
    # Same text as polyline.encode(points, 5), rounding each coordinate once instead of twice.
    points[0]
    parts: list[str] = []
    add = parts.append
    previous_latitude = 0
    previous_longitude = 0
    for point in points:
        scaled = point[0] * 100000
        latitude = int(scaled + 0.5) if scaled >= 0 else -int(0.5 - scaled)
        scaled = point[1] * 100000
        longitude = int(scaled + 0.5) if scaled >= 0 else -int(0.5 - scaled)
        for change in (latitude - previous_latitude, longitude - previous_longitude):
            value = change << 1 if change >= 0 else ~(change << 1)
            if value < 32:
                add(chr(value + 63))
            elif value < 1024:
                add(chr((value & 31) + 95) + chr((value >> 5) + 63))
            else:
                last = (value.bit_length() - 1) // 5 * 5
                for shift in range(0, last, 5):
                    add(chr((value >> shift & 31) + 95))
                add(chr((value >> last) + 63))
        previous_latitude = latitude
        previous_longitude = longitude
    return "".join(parts)


def merge_segments(pieces: list[Piece], score_rows: list[ScoreRow]) -> list[RoadQualitySegment]:
    rows = {int(row.ordinal): row for row in score_rows}
    find_row = rows.get
    merged: list[tuple] = []
    current_band = ""
    points: list[tuple[float, float]] = []
    weighted_quality = 0.0
    weighted_confidence = 0.0
    weight = 0
    observation_count = 0
    for piece in pieces:
        row = find_row(piece["ordinal"])
        if row:
            count = int(row.observation_count or 0)
            quality = row.road_quality
            confidence = row.confidence
            if quality is None:
                band = "unknown"
            else:
                quality = float(quality)
                band = quality_band(quality)
            confidence = 0.0 if confidence is None else float(confidence)
            piece_weight = 1 if 1 > count else count
        else:
            count = 0
            quality = None
            confidence = 0.0
            band = "unknown"
            piece_weight = 1
        if band == current_band:
            points.append(piece["points"][-1])
            weighted_quality += (quality or 0) * piece_weight
            weighted_confidence += confidence * piece_weight
            weight += piece_weight
            observation_count += count
            continue
        if current_band:
            merged.append(
                (
                    current_band,
                    points,
                    weighted_quality,
                    weighted_confidence,
                    weight,
                    observation_count,
                )
            )
        current_band = band
        points = list(piece["points"])
        weighted_quality = (quality or 0) * piece_weight
        weighted_confidence = confidence * piece_weight
        weight = piece_weight
        observation_count = count
    if current_band:
        merged.append(
            (
                current_band,
                points,
                weighted_quality,
                weighted_confidence,
                weight,
                observation_count,
            )
        )
    return [
        RoadQualitySegment(
            encoded_polyline=encode_points(item_points),
            road_quality=round(item_quality / item_weight, 1) if band != "unknown" else None,
            observation_count=item_count,
            confidence=round(item_confidence / item_weight, 3),
            status="observed" if band != "unknown" else "unknown",
        )
        for band, item_points, item_quality, item_confidence, item_weight, item_count in merged
    ]
