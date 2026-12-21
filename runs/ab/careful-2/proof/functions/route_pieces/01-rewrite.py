def encode_points(points: list[tuple[float, float]]) -> str:
    # Same text as polyline.encode(points, 5), rounding each coordinate once instead of twice.
    points[0]
    parts: list[str] = []
    add = parts.append
    previous_latitude = 0
    previous_longitude = 0
    for point in points:
        scaled = point[0] * 100000
        latitude = int(scaled + 0.5) if scaled >= 0 else -int(0.5 - scaled)
        scaled = point[1] * 100000
        longitude = int(scaled + 0.5) if scaled >= 0 else -int(0.5 - scaled)
        for change in (latitude - previous_latitude, longitude - previous_longitude):
            value = change << 1 if change >= 0 else ~(change << 1)
            if value < 32:
                add(chr(value + 63))
            elif value < 1024:
                add(chr((value & 31) + 95) + chr((value >> 5) + 63))
            else:
                last = (value.bit_length() - 1) // 5 * 5
                for shift in range(0, last, 5):
                    add(chr((value >> shift & 31) + 95))
                add(chr((value >> last) + 63))
        previous_latitude = latitude
        previous_longitude = longitude
    return "".join(parts)


def route_pieces(encoded: str, target_meters: float) -> list[Piece]:
    points = polyline.decode(encoded)
    pieces: list[Piece] = []
    ordinal = 0
    sha256 = hashlib.sha256
    for start, end in zip(points, points[1:], strict=False):
        subdivisions = max(1, math.ceil(distance_meters(start, end) / target_meters))
        start_latitude, start_longitude = start
        latitude_change = end[0] - start_latitude
        longitude_change = end[1] - start_longitude
        ratio = 0 / subdivisions
        latitude = start_latitude + latitude_change * ratio
        longitude = start_longitude + longitude_change * ratio
        first = (latitude, longitude)
        first_wkt = f"{longitude} {latitude}"
        first_key = f"{latitude:.6f},{longitude:.6f}"
        for index in range(1, subdivisions + 1):
            ratio = index / subdivisions
            latitude = start_latitude + latitude_change * ratio
            longitude = start_longitude + longitude_change * ratio
            second = (latitude, longitude)
            second_wkt = f"{longitude} {latitude}"
            second_key = f"{latitude:.6f},{longitude:.6f}"
            canonical = (
                f"{second_key}|{first_key}"
                if second_key < first_key
                else f"{first_key}|{second_key}"
            )
            route_points = [first, second]
            pieces.append(
                {
                    "ordinal": ordinal,
                    "points": route_points,
                    "wkt": f"SRID=4326;LINESTRING({first_wkt},{second_wkt})",
                    "encoded_polyline": encode_points(route_points),
                    "segment_hash": sha256(canonical.encode()).hexdigest(),
                }
            )
            ordinal += 1
            first = second
            first_wkt = second_wkt
            first_key = second_key
    return pieces
