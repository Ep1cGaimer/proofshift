def match_roads(pieces: list[Piece], roads: list[Road], radius: float) -> list[str]:
    """Follows the lateral join in OSM_SEGMENT_QUALITY_SQL: nearest road within the radius."""
    latitude_scale = 111_320
    matched: list[str] = []
    if not roads:
        for piece in pieces:
            matched.append("")
        return matched
    for piece in pieces:
        center = piece_center(piece)
        latitude = center[0]
        longitude = center[1]
        best_id = ""
        best_distance = radius
        for road in roads:
            road_latitude = road.latitude
            distance = math.hypot(
                (latitude - road_latitude) * latitude_scale,
                (longitude - road.longitude)
                * (latitude_scale * math.cos(math.radians((road_latitude + latitude) / 2))),
            )
            if distance < best_distance:
                best_distance = distance
                best_id = road.segment_id
        matched.append(best_id)
    return matched
