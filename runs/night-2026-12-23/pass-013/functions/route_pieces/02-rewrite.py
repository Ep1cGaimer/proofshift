def route_pieces(encoded: str, target_meters: float) -> list[Piece]:
    points = polyline.decode(encoded)
    pieces: list[Piece] = []
    ordinal = 0
    for start, end in zip(points, points[1:], strict=False):
        subdivisions = max(1, math.ceil(distance_meters(start, end) / target_meters))
        ratio_end = 0 / subdivisions
        first = (
            start[0] + (end[0] - start[0]) * ratio_end,
            start[1] + (end[1] - start[1]) * ratio_end,
        )
        latitude_delta = end[0] - start[0]
        longitude_delta = end[1] - start[1]
        first_text = f"{first[0]:.6f},{first[1]:.6f}"
        for index in range(subdivisions):
            ratio_end = (index + 1) / subdivisions
            second = (
                start[0] + latitude_delta * ratio_end,
                start[1] + longitude_delta * ratio_end,
            )
            route_points = [first, second]
            second_text = f"{second[0]:.6f},{second[1]:.6f}"
            pieces.append(
                {
                    "ordinal": ordinal,
                    "points": route_points,
                    "wkt": f"SRID=4326;LINESTRING({first[1]} {first[0]},{second[1]} {second[0]})",
                    "encoded_polyline": polyline.encode(route_points, 5),
                    "segment_hash": hashlib.sha256(
                        (
                            f"{second_text}|{first_text}"
                            if second_text < first_text
                            else f"{first_text}|{second_text}"
                        ).encode()
                    ).hexdigest(),
                }
            )
            ordinal += 1
            first = second
            first_text = second_text
    return pieces
