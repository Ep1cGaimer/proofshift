def match_roads(pieces: list[Piece], roads: list[Road], radius: float) -> list[str]:
    """Follows the lateral join in OSM_SEGMENT_QUALITY_SQL: nearest road within the radius."""
    if not roads:
        return ["" for _ in pieces]
    latitude_scale = 111_320
    located = [(road.latitude, road.longitude, road.segment_id) for road in roads]
    matched: list[str] = []
    for piece in pieces:
        center_latitude, center_longitude = piece_center(piece)
        best_id = ""
        best_distance = radius
        for latitude, longitude, segment_id in located:
            distance = math.hypot(
                (center_latitude - latitude) * latitude_scale,
                (center_longitude - longitude)
                * (latitude_scale * math.cos(math.radians((latitude + center_latitude) / 2))),
            )
            if distance < best_distance:
                best_distance = distance
                best_id = segment_id
        matched.append(best_id)
    return matched
