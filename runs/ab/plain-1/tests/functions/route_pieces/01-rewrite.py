def _signed_text(value: int) -> str:
    value = value << 1 if value >= 0 else ~(value << 1)
    if value < 32:
        return chr(value + 63)
    text = ""
    while value >= 32:
        text += chr((value & 31) + 95)
        value >>= 5
    return text + chr(value + 63)


def _point_texts(latitude: float, longitude: float) -> tuple[str, str, int, int, str]:
    scaled = latitude * 100000
    row = int(scaled + 0.5) if scaled >= 0 else -int(0.5 - scaled)
    scaled = longitude * 100000
    column = int(scaled + 0.5) if scaled >= 0 else -int(0.5 - scaled)
    return (
        f"{longitude} {latitude}",
        f"{latitude:.6f},{longitude:.6f}",
        row,
        column,
        _signed_text(row) + _signed_text(column),
    )


def route_pieces(encoded: str, target_meters: float) -> list[Piece]:
    points = polyline.decode(encoded)
    pieces: list[Piece] = []
    if len(points) < 2:
        return pieces
    append = pieces.append
    sha256 = hashlib.sha256
    ceil = math.ceil
    cos = math.cos
    radians = math.radians
    hypot = math.hypot
    texts: dict[int, str] = {}
    ordinal = 0
    second = points[0]
    wkt_b, key_b, row_b, column_b, head_b = _point_texts(second[0], second[1])
    for position in range(len(points) - 1):
        start = points[position]
        end = points[position + 1]
        if second != start:
            wkt_b, key_b, row_b, column_b, head_b = _point_texts(start[0], start[1])
        second = start
        start_latitude, start_longitude = start
        latitude_step = end[0] - start_latitude
        longitude_step = end[1] - start_longitude
        subdivisions = ceil(
            hypot(
                latitude_step * 111_320,
                longitude_step * (111_320 * cos(radians((start_latitude + end[0]) / 2))),
            )
            / target_meters
        )
        if subdivisions < 1:
            subdivisions = 1
        for index in range(1, subdivisions + 1):
            first = second
            wkt_a = wkt_b
            key_a = key_b
            row_a = row_b
            column_a = column_b
            head_a = head_b
            ratio = index / subdivisions
            latitude = start_latitude + latitude_step * ratio
            longitude = start_longitude + longitude_step * ratio
            second = (latitude, longitude)
            wkt_b, key_b, row_b, column_b, head_b = _point_texts(latitude, longitude)
            row_text = texts.get(row_b - row_a)
            if row_text is None:
                row_text = texts[row_b - row_a] = _signed_text(row_b - row_a)
            column_text = texts.get(column_b - column_a)
            if column_text is None:
                column_text = texts[column_b - column_a] = _signed_text(column_b - column_a)
            canonical = f"{key_a}|{key_b}" if key_a <= key_b else f"{key_b}|{key_a}"
            append(
                {
                    "ordinal": ordinal,
                    "points": [first, second],
                    "wkt": f"SRID=4326;LINESTRING({wkt_a},{wkt_b})",
                    "encoded_polyline": head_a + row_text + column_text,
                    "segment_hash": sha256(canonical.encode()).hexdigest(),
                }
            )
            ordinal += 1
    return pieces
