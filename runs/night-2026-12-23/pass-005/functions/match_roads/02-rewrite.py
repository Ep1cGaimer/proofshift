def match_roads(pieces: list[Piece], roads: list[Road], radius: float) -> list[str]:
    """Follows the lateral join in OSM_SEGMENT_QUALITY_SQL: nearest road within the radius."""
    matched: list[str] = []
    for piece in pieces:
        best_id = ""
        best_distance = radius
        if roads:
            center = piece_center(piece)
            for road in roads:
                if (distance := distance_meters(
                    (road.latitude, road.longitude), center
                )) < best_distance:
                    best_distance = distance
                    best_id = road.segment_id
        matched.append(best_id)
    return matched
