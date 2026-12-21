def _fast_decode(encoded):
    deltas = []
    add = deltas.append
    result = 0
    shift = 0
    for code in map(ord, encoded):
        code -= 63
        if code >= 32:
            result |= (code & 31) << shift
            shift += 5
        else:
            result |= (code & 31) << shift
            add(~(result >> 1) if result & 1 else result >> 1)
            result = 0
            shift = 0
    if shift or len(deltas) & 1:
        raise IndexError("string index out of range")
    points = []
    push = points.append
    lat = 0
    lng = 0
    numbers = iter(deltas)
    for lat_change, lng_change in zip(numbers, numbers):
        lat += lat_change
        lng += lng_change
        push((lat / 100000.0, lng / 100000.0))
    return points


def _encode_number(number):
    number <<= 1
    if number < 0:
        number = ~number
    text = ""
    while number >= 32:
        text += chr(95 + (number & 31))
        number >>= 5
    return text + chr(number + 63)


def _describe(lat, lng):
    value = lat * 100000
    lat_units = int(value + 0.5) if value >= 0 else -int(0.5 - value)
    value = lng * 100000
    lng_units = int(value + 0.5) if value >= 0 else -int(0.5 - value)
    return (
        (lat, lng),
        f"{lng} {lat}",
        f"{lat:.6f},{lng:.6f}",
        lat_units,
        lng_units,
        _encode_number(lat_units) + _encode_number(lng_units),
    )


def route_pieces(encoded: str, target_meters: float) -> list[Piece]:
    points = _fast_decode(encoded)
    pieces: list[Piece] = []
    if len(points) < 2:
        return pieces
    add = pieces.append
    sha256 = hashlib.sha256
    ceil = math.ceil
    ordinal = 0
    current = _describe(*points[0])
    start = points[0]
    for end in points[1:]:
        subdivisions = max(1, ceil(distance_meters(start, end) / target_meters))
        start_lat, start_lng = start
        lat_span = end[0] - start_lat
        lng_span = end[1] - start_lng
        if current[0] != start:
            current = _describe(start_lat, start_lng)
        first, first_wkt, first_key, first_lat, first_lng, first_code = current
        for index in range(1, subdivisions + 1):
            ratio = index / subdivisions
            current = _describe(start_lat + lat_span * ratio, start_lng + lng_span * ratio)
            second, second_wkt, second_key, second_lat, second_lng, second_code = current
            canonical = (
                f"{first_key}|{second_key}"
                if first_key <= second_key
                else f"{second_key}|{first_key}"
            )
            add(
                {
                    "ordinal": ordinal,
                    "points": [first, second],
                    "wkt": f"SRID=4326;LINESTRING({first_wkt},{second_wkt})",
                    "encoded_polyline": first_code
                    + _encode_number(second_lat - first_lat)
                    + _encode_number(second_lng - first_lng),
                    "segment_hash": sha256(canonical.encode()).hexdigest(),
                }
            )
            ordinal += 1
            first, first_wkt, first_key, first_lat, first_lng, first_code = current
        start = end
    return pieces
