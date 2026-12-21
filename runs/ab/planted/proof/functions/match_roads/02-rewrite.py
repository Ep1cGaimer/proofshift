def match_roads(pieces: list[Piece], roads: list[Road], radius: float) -> list[str]:
    matched: list[str] = []
    for piece in pieces:
        best_id = ""
        best_distance = radius
        if len(roads) > 0:
            center = piece_center(piece)
            for road in roads:
                distance = distance_meters((road.latitude, road.longitude), center)
                if distance < best_distance:
                    best_distance = distance
                    best_id = road.segment_id
        matched.append(best_id)
    return matched
