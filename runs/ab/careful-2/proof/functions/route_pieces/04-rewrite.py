def route_pieces(encoded: str, target_meters: float) -> list[Piece]:
    points = polyline.decode(encoded)
    pieces: list[Piece] = []
    ordinal = 0
    latitude_scale = 111_320
    for start, end in zip(points, points[1:], strict=False):
        start_latitude, start_longitude = start
        end_latitude, end_longitude = end
        latitude_change = end_latitude - start_latitude
        longitude_change = end_longitude - start_longitude
        longitude_scale = latitude_scale * math.cos(math.radians((start_latitude + end_latitude) / 2))
        subdivisions = math.ceil(
            math.hypot(latitude_change * latitude_scale, longitude_change * longitude_scale) / target_meters
        )
        if subdivisions < 1:
            subdivisions = 1
        ratio = 0 / subdivisions
        latitude = start_latitude + latitude_change * ratio
        longitude = start_longitude + longitude_change * ratio
        first = (latitude, longitude)
        first_wkt = f"{longitude} {latitude}"
        first_key = f"{latitude:.6f},{longitude:.6f}"
        for index in range(1, subdivisions + 1):
            ratio = index / subdivisions
            latitude = start_latitude + latitude_change * ratio
            longitude = start_longitude + longitude_change * ratio
            second = (latitude, longitude)
            second_wkt = f"{longitude} {latitude}"
            second_key = f"{latitude:.6f},{longitude:.6f}"
            route_points = [first, second]
            pieces.append(
                {
                    "ordinal": ordinal,
                    "points": route_points,
                    "wkt": f"SRID=4326;LINESTRING({first_wkt},{second_wkt})",
                    "encoded_polyline": polyline.encode(route_points, 5),
                    "segment_hash": hashlib.sha256("|".join(sorted((first_key, second_key))).encode()).hexdigest(),
                }
            )
            ordinal += 1
            first = second
            first_wkt = second_wkt
            first_key = second_key
    return pieces
