def match_roads(pieces: list[Piece], roads: list[Road], radius: float) -> list[str]:
    matched: list[str] = []
    for piece in pieces:
        best_id = ""
        best_distance = radius
        if roads:
            center_latitude = piece["points"][0]
            center_longitude = piece["points"][-1]
            center_latitude, center_longitude = (
                (center_latitude[0] + center_longitude[0]) / 2,
                (center_latitude[1] + center_longitude[1]) / 2,
            )
            for road in roads:
                road_latitude = road.latitude
                longitude_scale = 111320 * math.cos(
                    math.radians((road_latitude + center_latitude) / 2)
                )
                distance = math.hypot(
                    (center_latitude - road_latitude) * 111320,
                    (center_longitude - road.longitude) * longitude_scale,
                )
                if distance < best_distance:
                    best_distance = distance
                    best_id = road.segment_id
        matched.append(best_id)
    return matched
