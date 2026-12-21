def can_reuse_encoding(encoded: str, point_count: int) -> bool:
    # True when every value is written in the shortest standard form and small enough
    # that decoding, dividing and rounding gives back the same integer.
    if point_count > 65536 or not encoded.isascii():
        return False
    raw = encoded.encode()
    if raw.translate(None, bytes(range(63, 127))):
        return False
    shape = raw.translate(bytes([126 if code >= 95 else code for code in range(256)]))
    return b"~?" not in shape and b"~~~~~~~" not in shape


def route_chunks(name: str, encoded: str, edges_per_chunk: int) -> list[Chunk]:
    points = polyline.decode(encoded)
    chunks: list[Chunk] = []
    point_count = len(points)
    starts = range(0, point_count - 1, edges_per_chunk)
    if point_count < 2 or not starts:
        return chunks
    encode = polyline.encode
    sha256 = hashlib.sha256
    texts = [f"{longitude} {latitude}" for latitude, longitude in points]
    reuse = can_reuse_encoding(encoded, point_count)
    ends = [at for at, char in enumerate(encoded, 1) if char < "_"][1::2] if reuse else []
    for index, start in enumerate(starts):
        stop = min(start + edges_per_chunk + 1, point_count)
        chunk = points[start:stop]
        chunks.append({
            "segment_hash": sha256(f"demo:{name}:{index}".encode()).hexdigest(),
            "encoded_polyline": (
                encode(chunk[:1], 5) + encoded[ends[start] : ends[stop - 1]]
                if reuse
                else encode(chunk, 5)
            ),
            "wkt": f"SRID=4326;LINESTRING({','.join(texts[start:stop])})",
            "points": chunk,
        })
    return chunks
