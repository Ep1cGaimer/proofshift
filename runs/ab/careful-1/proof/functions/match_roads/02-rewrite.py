def match_roads(pieces: list[Piece], roads: list[Road], radius: float) -> list[str]:
    """Follows the lateral join in OSM_SEGMENT_QUALITY_SQL: nearest road within the radius."""
    if not roads:
        return ["" for _ in pieces]
    matched: list[str] = []
    scale = 111_320
    for piece in pieces:
        center = piece_center(piece)
        center_latitude = center[0]
        center_longitude = center[1]
        best_id = ""
        best_distance = radius
        for road in roads:
            latitude = road.latitude
            distance = math.hypot(
                (center_latitude - latitude) * scale,
                (center_longitude - road.longitude)
                * (scale * math.cos(math.radians((latitude + center_latitude) / 2))),
            )
            if distance < best_distance:
                best_distance = distance
                best_id = road.segment_id
        matched.append(best_id)
    return matched
