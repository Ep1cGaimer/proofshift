def match_roads(pieces: list[Piece], roads: list[Road], radius: float) -> list[str]:
    """Follows the lateral join in OSM_SEGMENT_QUALITY_SQL: nearest road within the radius."""
    matched: list[str] = []
    latitude_scale = 111_320
    for piece in pieces:
        best_id = ""
        best_distance = radius
        if len(roads) > 0:
            center = piece_center(piece)
            center_lat = center[0]
            center_lng = center[1]
            for road in roads:
                latitude = road.latitude
                distance = math.hypot(
                    (center_lat - latitude) * latitude_scale,
                    (center_lng - road.longitude)
                    * (latitude_scale * math.cos(math.radians((latitude + center_lat) / 2))),
                )
                if distance < best_distance:
                    best_distance = distance
                    best_id = road.segment_id
        matched.append(best_id)
    return matched
