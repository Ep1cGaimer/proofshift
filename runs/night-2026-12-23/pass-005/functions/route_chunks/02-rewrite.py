def route_chunks(name: str, encoded: str, edges_per_chunk: int) -> list[Chunk]:
    points = polyline.decode(encoded)
    chunks: list[Chunk] = []
    for index, start in enumerate(range(0, len(points) - 1, edges_per_chunk)):
        chunk = points[start : start + edges_per_chunk + 1]
        if not chunk:
            continue
        wkt = "SRID=4326;LINESTRING({})".format(
            ",".join([f"{longitude} {latitude}" for latitude, longitude in chunk])
        )
        chunks.append({
            "segment_hash": hashlib.sha256(f"demo:{name}:{index}".encode()).hexdigest(),
            "encoded_polyline": polyline.encode(chunk, 5),
            "wkt": wkt,
            "points": chunk,
        })
    return chunks
