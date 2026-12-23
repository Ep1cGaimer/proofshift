def route_chunks(name: str, encoded: str, edges_per_chunk: int) -> list[Chunk]:
    points = polyline.decode(encoded)
    return [
        {
            "segment_hash": hashlib.sha256(f"demo:{name}:{index}".encode()).hexdigest(),
            "encoded_polyline": polyline.encode(chunk, 5),
            "wkt": (
                "SRID=4326;LINESTRING("
                + ",".join([f"{longitude} {latitude}" for latitude, longitude in chunk])
                + ")"
            ),
            "points": chunk,
        }
        for index, start in enumerate(range(0, len(points) - 1, edges_per_chunk))
        if len(chunk := points[start : start + edges_per_chunk + 1]) >= 2
    ]
