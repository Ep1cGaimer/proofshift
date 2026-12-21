def encode_value(coord: int) -> str:
    coord = coord << 1 if coord >= 0 else ~(coord << 1)
    if coord < 32:
        return chr(coord + 63)
    if coord < 1024:
        return chr((coord & 31) + 95) + chr((coord >> 5) + 63)
    text = ""
    for _ in range((coord.bit_length() - 1) // 5):
        text += chr((coord & 31) + 95)
        coord >>= 5
    return text + chr(coord + 63)


def encode_points(points: list[tuple[float, float]]) -> str:
    if not points:
        return polyline.encode(points, 5)
    floor = math.floor
    fabs = math.fabs
    parts: list[str] = []
    last_latitude = 0
    last_longitude = 0
    for point in points:
        scaled = point[0] * 100000
        latitude = floor(fabs(scaled) + 0.5)
        if scaled < 0:
            latitude = -latitude
        scaled = point[1] * 100000
        longitude = floor(fabs(scaled) + 0.5)
        if scaled < 0:
            longitude = -longitude
        parts.append(encode_value(latitude - last_latitude))
        parts.append(encode_value(longitude - last_longitude))
        last_latitude = latitude
        last_longitude = longitude
    return "".join(parts)


def route_chunks(name: str, encoded: str, edges_per_chunk: int) -> list[Chunk]:
    points = polyline.decode(encoded)
    chunks: list[Chunk] = []
    size = len(points)
    for index, start in enumerate(range(0, size - 1, edges_per_chunk)):
        chunk = points[start : min(start + edges_per_chunk + 1, size)]
        if len(chunk) < 2:
            continue
        wkt_points = ",".join([f"{longitude} {latitude}" for latitude, longitude in chunk])
        chunks.append({
            "segment_hash": hashlib.sha256(f"demo:{name}:{index}".encode()).hexdigest(),
            "encoded_polyline": encode_points(chunk),
            "wkt": f"SRID=4326;LINESTRING({wkt_points})",
            "points": chunk,
        })
    return chunks
