def route_pieces(encoded: str, target_meters: float) -> list[Piece]:
    points = polyline.decode(encoded)
    pieces: list[Piece] = []
    ordinal = 0
    for start, end in zip(points, points[1:], strict=False):
        subdivisions = max(1, math.ceil(distance_meters(start, end) / target_meters))
        delta_latitude = end[0] - start[0]
        delta_longitude = end[1] - start[1]
        ratio = 0 / subdivisions
        first = (start[0] + delta_latitude * ratio, start[1] + delta_longitude * ratio)
        first_text = f"{first[0]:.6f},{first[1]:.6f}"
        for index in range(subdivisions):
            ratio = (index + 1) / subdivisions
            second = (start[0] + delta_latitude * ratio, start[1] + delta_longitude * ratio)
            second_text = f"{second[0]:.6f},{second[1]:.6f}"
            forward = first[0] < second[0] or (first[0] == second[0] and first[1] <= second[1])
            canonical = first_text + "|" + second_text if forward else second_text + "|" + first_text
            pieces.append(
                {
                    "ordinal": ordinal,
                    "points": [first, second],
                    "wkt": f"SRID=4326;LINESTRING({first[1]} {first[0]},{second[1]} {second[0]})",
                    "encoded_polyline": polyline.encode([first, second], 5),
                    "segment_hash": hashlib.sha256(canonical.encode()).hexdigest(),
                }
            )
            first = second
            first_text = second_text
            ordinal += 1
    return pieces
