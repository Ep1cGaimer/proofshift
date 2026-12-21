def match_roads(pieces: list[Piece], roads: list[Road], radius: float) -> list[str]:
    centers = [piece_center(piece) for piece in pieces]
    matched: list[str] = []
    for center in centers:
        best_id = ""
        best_distance = radius
        for road in roads:
            distance = distance_meters((road.latitude, road.longitude), center)
            if distance < best_distance:
                best_distance = distance
                best_id = road.segment_id
        matched.append(best_id)
    return matched
