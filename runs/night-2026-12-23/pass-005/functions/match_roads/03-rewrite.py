def match_roads(pieces: list[Piece], roads: list[Road], radius: float) -> list[str]:
    """Follows the lateral join in OSM_SEGMENT_QUALITY_SQL: nearest road within the radius."""
    matched: list[str] = []
    for piece in pieces:
        best_id = ""
        best_distance = radius
        if roads:
            center = piece_center(piece)
            for road in roads:
                distance = (road.latitude, road.longitude)
                distance = (
                    distance,
                    111_320 * math.cos(
                        math.radians((distance[0] + center[0]) / 2)
                    ),
                )
                distance = math.hypot(
                    (center[0] - distance[0][0]) * 111_320,
                    (center[1] - distance[0][1]) * distance[1],
                )
                if distance < best_distance:
                    best_distance = distance
                    best_id = road.segment_id
        matched.append(best_id)
    return matched
