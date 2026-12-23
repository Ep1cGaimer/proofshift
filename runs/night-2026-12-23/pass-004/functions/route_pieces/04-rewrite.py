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
        canonical = f"{first[0]:.6f},{first[1]:.6f}"
        for index in range(subdivisions):
            ratio_end = (index + 1) / subdivisions
            second = (
                start[0] + (end[0] - start[0]) * ratio_end,
                start[1] + (end[1] - start[1]) * ratio_end,
            )
            route_points = [first, second]
            wkt = f"{second[0]:.6f},{second[1]:.6f}"
            pieces.append(
                {
                    "ordinal": ordinal,
                    "points": route_points,
                    "wkt": (
                        f"SRID=4326;LINESTRING({first[1]} {first[0]},"
                        f"{second[1]} {second[0]})"
                    ),
                    "encoded_polyline": polyline.encode(route_points, 5),
                    "segment_hash": hashlib.sha256(
                        "|".join(
                            (canonical, wkt)
                            if canonical <= wkt
                            else (wkt, canonical)
                        ).encode()
                    ).hexdigest(),
                }
            )
            ordinal += 1
            first = second
            canonical = wkt
    return pieces
