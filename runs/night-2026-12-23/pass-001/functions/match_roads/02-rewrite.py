def match_roads(pieces: list[Piece], roads: list[Road], radius: float) -> list[str]:
    """Nearest road within radius; retain scan order and strict comparison."""
    matched: list[str] = []
    for piece in pieces:
        best_id = ""
        best_distance = radius
        for road in roads:
            distance = distance_meters(
                (road.latitude, road.longitude),
                (
                    (piece["points"][0][0] + piece["points"][-1][0]) / 2,
                    (piece["points"][0][1] + piece["points"][-1][1]) / 2,
                ),
            )
            if distance < best_distance:
                best_distance = distance
                best_id = road.segment_id
        matched.append(best_id)
    return matched
