def match_roads(pieces: list[Piece], roads: list[Road], radius: float) -> list[str]:
    """Follows the lateral join in OSM_SEGMENT_QUALITY_SQL: nearest road within the radius."""
    if not roads:
        return [""] * len(pieces)
    matched: list[str] = []
    radians = math.radians
    cos = math.cos
    hypot = math.hypot
    located = [(road.latitude, road.longitude, road.segment_id) for road in roads]
    # Slightly wider than the radius, so rounding can never drop a road that is in range.
    margin = abs(radius) / 111_320 * 1.000001 + 1e-9
    for piece in pieces:
        center_lat, center_lng = piece_center(piece)
        low = center_lat - margin
        high = center_lat + margin
        best_id = ""
        best_distance = radius
        for latitude, longitude, segment_id in [
            item for item in located if low <= item[0] <= high
        ]:
            distance = hypot(
                (center_lat - latitude) * 111_320,
                (center_lng - longitude) * (111_320 * cos(radians((latitude + center_lat) / 2))),
            )
            if distance < best_distance:
                best_distance = distance
                best_id = segment_id
        matched.append(best_id)
    return matched
