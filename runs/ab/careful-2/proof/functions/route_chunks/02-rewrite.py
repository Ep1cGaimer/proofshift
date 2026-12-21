def route_chunks(name: str, encoded: str, edges_per_chunk: int) -> list[Chunk]:
    points = polyline.decode(encoded)
    texts = [f"{longitude} {latitude}" for latitude, longitude in points]
    count = len(points)
    chunks: list[Chunk] = []
    for index, start in enumerate(range(0, count - 1, edges_per_chunk)):
        stop = min(start + edges_per_chunk + 1, count)
        chunk = points[start:stop]
        if len(chunk) < 2:
            continue
        chunks.append({
            "segment_hash": hashlib.sha256(f"demo:{name}:{index}".encode()).hexdigest(),
            "encoded_polyline": polyline.encode(chunk, 5),
            "wkt": f"SRID=4326;LINESTRING({','.join(texts[start:stop])})",
            "points": chunk,
        })
    return chunks
