def match_roads(pieces: list[Piece], roads: list[Road], radius: float) -> list[str]:
    matched: list[str] = []
    for piece in pieces:
        best_id = ""
        best_distance = radius
        if roads:
            center_latitude, center_longitude = piece_center(piece)
            for road in roads:
                latitude_scale = 111320
                mean_latitude = math.radians(
                    (road.latitude + center_latitude) / 2
                )
                longitude_scale = latitude_scale * math.cos(mean_latitude)
                distance = math.hypot(
                    (center_latitude - road.latitude) * latitude_scale,
                    (center_longitude - road.longitude) * longitude_scale,
                )
                if distance < best_distance:
                    best_distance = distance
                    best_id = road.segment_id
        matched.append(best_id)
    return matched
