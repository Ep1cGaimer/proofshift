def route_chunks(name: str, encoded: str, edges_per_chunk: int) -> list[Chunk]:
    # Unchanged baseline: I cannot substantiate a faster rewrite that also
    # guarantees no timing or peak-memory regression on every input.
    points = polyline.decode(encoded)
    chunks: list[Chunk] = []
    for index, start in enumerate(range(0, len(points) - 1, edges_per_chunk)):
        chunk = points[start : start + edges_per_chunk + 1]
        if len(chunk) < 2:
            continue
        wkt_points = ",".join([f"{longitude} {latitude}" for latitude, longitude in chunk])
        chunks.append({
            "segment_hash": hashlib.sha256(f"demo:{name}:{index}".encode()).hexdigest(),
            "encoded_polyline": polyline.encode(chunk, 5),
            "wkt": f"SRID=4326;LINESTRING({wkt_points})",
            "points": chunk,
        })
    return chunks
