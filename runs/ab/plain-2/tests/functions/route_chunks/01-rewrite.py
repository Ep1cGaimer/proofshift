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


def _fast_encode(points):
    out = []
    add = out.append
    prev_lat = 0
    prev_lng = 0
    for point in points:
        value = point[0] * 100000
        lat = int(value + 0.5) if value >= 0 else -int(0.5 - value)
        value = point[1] * 100000
        lng = int(value + 0.5) if value >= 0 else -int(0.5 - value)
        delta = (lat - prev_lat) << 1
        if delta < 0:
            delta = ~delta
        while delta >= 32:
            add(95 + (delta & 31))
            delta >>= 5
        add(delta + 63)
        delta = (lng - prev_lng) << 1
        if delta < 0:
            delta = ~delta
        while delta >= 32:
            add(95 + (delta & 31))
            delta >>= 5
        add(delta + 63)
        prev_lat = lat
        prev_lng = lng
    return bytes(out).decode("ascii")


def route_chunks(name: str, encoded: str, edges_per_chunk: int) -> list[Chunk]:
    points = _fast_decode(encoded)
    chunks: list[Chunk] = []
    sha256 = hashlib.sha256
    for index, start in enumerate(range(0, len(points) - 1, edges_per_chunk)):
        chunk = points[start : start + edges_per_chunk + 1]
        if len(chunk) < 2:
            continue
        wkt_points = ",".join([f"{longitude} {latitude}" for latitude, longitude in chunk])
        chunks.append({
            "segment_hash": sha256(f"demo:{name}:{index}".encode()).hexdigest(),
            "encoded_polyline": _fast_encode(chunk),
            "wkt": f"SRID=4326;LINESTRING({wkt_points})",
            "points": chunk,
        })
    return chunks
