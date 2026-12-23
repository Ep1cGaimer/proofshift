def match_roads(pieces: list[Piece], roads: list[Road], radius: float) -> list[str]:
    """Follows the lateral join in OSM_SEGMENT_QUALITY_SQL: nearest road within the radius."""
    matched: list[str] = []
    for piece in pieces:
        best_id = ""
        best_distance = radius
        for road in roads:
            start = (road.latitude, road.longitude)
            first = piece["points"][0]
            last = piece["points"][-1]
            distance = distance_meters(
                start,
                ((first[0] + last[0]) / 2, (first[1] + last[1]) / 2),
            )
            if distance < best_distance:
                best_distance = distance
                best_id = road.segment_id
        matched.append(best_id)
    return matched
