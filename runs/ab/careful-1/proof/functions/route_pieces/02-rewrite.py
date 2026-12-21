def route_pieces(encoded: str, target_meters: float) -> list[Piece]:
    points = polyline.decode(encoded)
    pieces: list[Piece] = []
    ordinal = 0
    for start, end in zip(points, points[1:], strict=False):
        subdivisions = max(1, math.ceil(distance_meters(start, end) / target_meters))
        latitude = start[0]
        longitude = start[1]
        latitude_step = end[0] - latitude
        longitude_step = end[1] - longitude
        ratio = 0 / subdivisions
        first = (latitude + latitude_step * ratio, longitude + longitude_step * ratio)
        first_wkt = f"{first[1]} {first[0]}"
        first_key = f"{first[0]:.6f},{first[1]:.6f}"
        for index in range(subdivisions):
            ratio = (index + 1) / subdivisions
            second = (latitude + latitude_step * ratio, longitude + longitude_step * ratio)
            second_wkt = f"{second[1]} {second[0]}"
            second_key = f"{second[0]:.6f},{second[1]:.6f}"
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
                    "encoded_polyline": polyline.encode(route_points, 5),
                    "segment_hash": hashlib.sha256(canonical.encode()).hexdigest(),
                }
            )
            ordinal += 1
            first = second
            first_wkt = second_wkt
            first_key = second_key
    return pieces
