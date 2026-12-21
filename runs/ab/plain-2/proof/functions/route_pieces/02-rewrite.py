def route_pieces(encoded: str, target_meters: float) -> list[Piece]:
    points = polyline.decode(encoded)
    pieces: list[Piece] = []
    ordinal = 0
    for start, end in zip(points, points[1:], strict=False):
        subdivisions = max(1, math.ceil(distance_meters(start, end) / target_meters))
        start_lat = start[0]
        start_lng = start[1]
        lat_span = end[0] - start_lat
        lng_span = end[1] - start_lng
        first_ratio = 0 / subdivisions
        first_lat = start_lat + lat_span * first_ratio
        first_lng = start_lng + lng_span * first_ratio
        first = (first_lat, first_lng)
        first_wkt = f"{first_lng} {first_lat}"
        first_key = f"{first_lat:.6f},{first_lng:.6f}"
        for index in range(subdivisions):
            ratio = (index + 1) / subdivisions
            lat = start_lat + lat_span * ratio
            lng = start_lng + lng_span * ratio
            second = (lat, lng)
            second_wkt = f"{lng} {lat}"
            second_key = f"{lat:.6f},{lng:.6f}"
            route_points = [first, second]
            canonical = (
                f"{first_key}|{second_key}"
                if first_key <= second_key
                else f"{second_key}|{first_key}"
            )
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
