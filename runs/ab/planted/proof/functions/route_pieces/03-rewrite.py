def route_pieces(encoded: str, target_meters: float) -> list[Piece]:
    points = polyline.decode(encoded)
    pieces: list[Piece] = []
    ordinal = 0
    for start, end in zip(points, points[1:], strict=False):
        subdivisions = max(1, math.ceil(distance_meters(start, end) / target_meters))
        start_latitude = start[0]
        start_longitude = start[1]
        delta_latitude = end[0] - start_latitude
        delta_longitude = end[1] - start_longitude
        ratio = 0 / subdivisions
        latitude = start_latitude + delta_latitude * ratio
        longitude = start_longitude + delta_longitude * ratio
        first = (latitude, longitude)
        first_text = f"{latitude:.6f},{longitude:.6f}"
        first_place = f"{longitude} {latitude}"
        for index in range(subdivisions):
            ratio = (index + 1) / subdivisions
            latitude = start_latitude + delta_latitude * ratio
            longitude = start_longitude + delta_longitude * ratio
            second = (latitude, longitude)
            second_text = f"{latitude:.6f},{longitude:.6f}"
            second_place = f"{longitude} {latitude}"
            canonical = f"{first_text}|{second_text}" if first_text <= second_text else f"{second_text}|{first_text}"
            pieces.append(
                {
                    "ordinal": ordinal,
                    "points": [first, second],
                    "wkt": f"SRID=4326;LINESTRING({first_place},{second_place})",
                    "encoded_polyline": polyline.encode([first, second], 5),
                    "segment_hash": hashlib.sha256(canonical.encode()).hexdigest(),
                }
            )
            first = second
            first_text = second_text
            first_place = second_place
            ordinal += 1
    return pieces
