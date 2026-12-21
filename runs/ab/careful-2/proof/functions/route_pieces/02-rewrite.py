def route_pieces(encoded: str, target_meters: float) -> list[Piece]:
    points = polyline.decode(encoded)
    pieces: list[Piece] = []
    ordinal = 0
    for start, end in zip(points, points[1:], strict=False):
        subdivisions = max(1, math.ceil(distance_meters(start, end) / target_meters))
        start_latitude = start[0]
        start_longitude = start[1]
        latitude_change = end[0] - start_latitude
        longitude_change = end[1] - start_longitude
        ratio = 0 / subdivisions
        latitude = start_latitude + latitude_change * ratio
        longitude = start_longitude + longitude_change * ratio
        first = (latitude, longitude)
        first_wkt = f"{longitude} {latitude}"
        first_key = f"{latitude:.6f},{longitude:.6f}"
        for index in range(subdivisions):
            ratio = (index + 1) / subdivisions
            latitude = start_latitude + latitude_change * ratio
            longitude = start_longitude + longitude_change * ratio
            second = (latitude, longitude)
            second_wkt = f"{longitude} {latitude}"
            second_key = f"{latitude:.6f},{longitude:.6f}"
            canonical = (
                f"{second_key}|{first_key}"
                if second_key < first_key
                else f"{first_key}|{second_key}"
            )
            route_points = [first, second]
            pieces.append(
                {
                    "ordinal": ordinal,
                    "points": route_points,
                    "wkt": f"SRID=4326;LINESTRING({first_wkt},{second_wkt})",
                    "encoded_polyline": polyline.encode(route_points, 5),
                    "segment_hash": hashlib.sha256(canonical.encode()).hexdigest(),
                }
            )
            ordinal += 1
            first = second
            first_wkt = second_wkt
            first_key = second_key
    return pieces
