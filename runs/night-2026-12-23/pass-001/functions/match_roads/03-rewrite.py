def match_roads(pieces: list[Piece], roads: list[Road], radius: float) -> list[str]:
    """Nearest road within radius, preserving scan order and strict comparison."""
    matched: list[str] = []
    for piece in pieces:
        best_id = ""
        best_distance = radius
        center = None
        for road in roads:
            position = (road.latitude, road.longitude)
            if center is None:
                center = piece_center(piece)
            distance = distance_meters(position, center)
            if distance < best_distance:
                best_distance = distance
                best_id = road.segment_id
        matched.append(best_id)
    return matched
