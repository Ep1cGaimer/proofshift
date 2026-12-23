def route_pieces(encoded: str, target_meters: float) -> list[Piece]:
    points = polyline.decode(encoded)
    pieces: list[Piece] = []
    ordinal = 0
    for edge_index in range(len(points) - 1):
        start = points[edge_index]
        end = points[edge_index + 1]
        subdivisions = math.ceil(distance_meters(start, end) / target_meters)
        if subdivisions < 1:
            subdivisions = 1
        ratio_end = 0 / subdivisions
        latitude_delta = end[0] - start[0]
        longitude_delta = end[1] - start[1]
        first = (
            start[0] + latitude_delta * ratio_end,
            start[1] + longitude_delta * ratio_end,
        )
        first_text = f"{first[0]:.6f},{first[1]:.6f}"
        first_wkt = f"{first[1]} {first[0]}"
        for index in range(1, subdivisions + 1):
            ratio_end = index / subdivisions
            second = (
                start[0] + latitude_delta * ratio_end,
                start[1] + longitude_delta * ratio_end,
            )
            route_points = [first, second]
            second_text = f"{second[0]:.6f},{second[1]:.6f}"
            second_wkt = f"{second[1]} {second[0]}"
            pieces.append(
                {
                    "ordinal": ordinal,
                    "points": route_points,
                    "wkt": f"SRID=4326;LINESTRING({first_wkt},{second_wkt})",
                    "encoded_polyline": polyline.encode(route_points, 5),
                    "segment_hash": hashlib.sha256(
                        (
                            f"{first_text}|{second_text}"
                            if first_text <= second_text
                            else f"{second_text}|{first_text}"
                        ).encode()
                    ).hexdigest(),
                }
            )
            ordinal += 1
            first = second
            first_text = second_text
            first_wkt = second_wkt
    return pieces
