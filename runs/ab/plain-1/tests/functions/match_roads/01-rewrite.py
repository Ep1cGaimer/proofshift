def _first_at_least(values: list[float], bound: float) -> int:
    low = 0
    high = len(values)
    while low < high:
        middle = (low + high) // 2
        if values[middle] < bound:
            low = middle + 1
        else:
            high = middle
    return low


def match_roads(pieces: list[Piece], roads: list[Road], radius: float) -> list[str]:
    """Follows the lateral join in OSM_SEGMENT_QUALITY_SQL: nearest road within the radius."""
    if not roads:
        return [""] * len(pieces)
    cos = math.cos
    radians = math.radians
    hypot = math.hypot
    by_latitude = sorted(
        [
            (road.latitude, index, road.longitude)
            for index, road in enumerate(roads)
            if road.latitude == road.latitude
        ]
    )
    latitudes = [item[0] for item in by_latitude]
    size = len(latitudes)
    matched: list[str] = []
    for piece in pieces:
        points = piece["points"]
        first = points[0]
        last = points[-1]
        latitude = (first[0] + last[0]) / 2
        longitude = (first[1] + last[1]) / 2
        best_index = -1
        best_distance = radius
        # A little wider than the best distance, so rounding never drops an exact tie.
        reach = best_distance / 111_320 * 1.000001 + 1e-9
        middle = _first_at_least(latitudes, latitude)
        for positions in (range(middle, size), range(middle - 1, -1, -1)):
            for position in positions:
                road_latitude, index, road_longitude = by_latitude[position]
                step = latitude - road_latitude
                if step > reach or -step > reach:
                    break
                distance = hypot(
                    step * 111_320,
                    (longitude - road_longitude)
                    * (111_320 * cos(radians((road_latitude + latitude) / 2))),
                )
                if distance < best_distance:
                    best_distance = distance
                    best_index = index
                    reach = best_distance / 111_320 * 1.000001 + 1e-9
                elif distance == best_distance and index < best_index:
                    best_index = index
        matched.append(roads[best_index].segment_id if best_index >= 0 else "")
    return matched
