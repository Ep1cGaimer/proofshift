def route_chunks(name: str, encoded: str, edges_per_chunk: int) -> list[Chunk]:
    points = polyline.decode(encoded)
    texts = [f"{longitude} {latitude}" for latitude, longitude in points]
    chunks: list[Chunk] = []
    size = len(points)
    for index, start in enumerate(range(0, size - 1, edges_per_chunk)):
        stop = min(start + edges_per_chunk + 1, size)
        chunk = points[start:stop]
        if len(chunk) < 2:
            continue
        wkt_points = ",".join(texts[start:stop])
        chunks.append({
            "segment_hash": hashlib.sha256(f"demo:{name}:{index}".encode()).hexdigest(),
            "encoded_polyline": polyline.encode(chunk, 5),
            "wkt": f"SRID=4326;LINESTRING({wkt_points})",
            "points": chunk,
        })
    return chunks
