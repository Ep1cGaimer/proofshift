def match_roads(pieces: list[Piece], roads: list[Road], radius: float) -> list[str]:
    """Follows the lateral join in OSM_SEGMENT_QUALITY_SQL: nearest road within the radius."""
    if not roads:
        return ["" for _ in pieces]
    matched: list[str] = []
    places = [(road.latitude, road.longitude, road.segment_id) for road in roads]
    radians = math.radians
    cos = math.cos
    hypot = math.hypot
    # A road whose north-south distance alone is clearly over the best distance can't be nearer.
    # The margin covers rounding in hypot; the outer bound leaves infinities to the full formula.
    first_limit = radius * 1.000001
    for piece in pieces:
        center = piece_center(piece)
        center_latitude = center[0]
        center_longitude = center[1]
        best_id = ""
        best_distance = radius
        limit = first_limit
        for latitude, longitude, segment_id in places:
            north = (center_latitude - latitude) * 111_320
            if limit < north < 1e200 or limit < -north < 1e200:
                continue
            distance = hypot(
                north,
                (center_longitude - longitude)
                * (111_320 * cos(radians((latitude + center_latitude) / 2))),
            )
            if distance < best_distance:
                best_distance = distance
                best_id = segment_id
                limit = distance * 1.000001
        matched.append(best_id)
    return matched
