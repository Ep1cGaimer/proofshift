def match_roads(pieces: list[Piece], roads: list[Road], radius: float) -> list[str]:
    """Follows the lateral join in OSM_SEGMENT_QUALITY_SQL: nearest road within the radius."""
    if not roads:
        return ["" for _ in pieces]
    matched: list[str] = []
    if not pieces:
        return matched
    radians = math.radians
    cos = math.cos
    hypot = math.hypot
    located = [(road.latitude, road.longitude, road) for road in roads]
    for piece in pieces:
        center_latitude, center_longitude = piece_center(piece)
        best_id = ""
        best_distance = radius
        # The distance is never below its north-south part, so a road whose latitude alone is
        # clearly too far can be skipped. Huge values take the full path, where cos may raise.
        limit = radius * 1.000001 if radius > 0 else 0.0
        for latitude, longitude, road in located:
            north = (center_latitude - latitude) * 111_320
            if limit < north < 1e9 or limit < -north < 1e9:
                # Still subtract, so a missing longitude raises as before.
                center_longitude - longitude
                continue
            longitude_scale = 111_320 * cos(radians((latitude + center_latitude) / 2))
            distance = hypot(north, (center_longitude - longitude) * longitude_scale)
            if distance < best_distance:
                best_distance = distance
                best_id = road.segment_id
                limit = distance * 1.000001
        matched.append(best_id)
    return matched
