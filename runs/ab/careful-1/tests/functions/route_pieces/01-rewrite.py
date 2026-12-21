def route_pieces(encoded: str, target_meters: float) -> list[Piece]:
    points = polyline.decode(encoded)
    pieces: list[Piece] = []
    ordinal = 0
    encode = polyline.encode
    sha256 = hashlib.sha256
    for start, end in zip(points, points[1:], strict=False):
        subdivisions = max(1, math.ceil(distance_meters(start, end) / target_meters))
        latitude, longitude = start
        latitude_step = end[0] - latitude
        longitude_step = end[1] - longitude
        first_latitude = latitude + latitude_step * 0.0
        first_longitude = longitude + longitude_step * 0.0
        first = (first_latitude, first_longitude)
        first_wkt = f"{first_longitude} {first_latitude}"
        first_key = f"{first_latitude:.6f},{first_longitude:.6f}"
        for index in range(1, subdivisions + 1):
            ratio = index / subdivisions
            second_latitude = latitude + latitude_step * ratio
            second_longitude = longitude + longitude_step * ratio
            second = (second_latitude, second_longitude)
            second_wkt = f"{second_longitude} {second_latitude}"
            second_key = f"{second_latitude:.6f},{second_longitude:.6f}"
            route_points = [first, second]
            if second_key < first_key:
                canonical = f"{second_key}|{first_key}"
            else:
                canonical = f"{first_key}|{second_key}"
            pieces.append(
                {
                    "ordinal": ordinal,
                    "points": route_points,
                    "wkt": f"SRID=4326;LINESTRING({first_wkt},{second_wkt})",
                    "encoded_polyline": encode(route_points, 5),
                    "segment_hash": sha256(canonical.encode()).hexdigest(),
                }
            )
            ordinal += 1
            first = second
            first_wkt = second_wkt
            first_key = second_key
    return pieces
