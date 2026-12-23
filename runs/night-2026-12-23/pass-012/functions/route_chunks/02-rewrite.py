def route_chunks(name: str, encoded: str, edges_per_chunk: int) -> list[Chunk]:
    points = polyline.decode(encoded)
    return [
        {
            "segment_hash": hashlib.sha256(f"demo:{name}:{index}".encode()).hexdigest(),
            "encoded_polyline": polyline.encode(chunk, 5),
            "wkt": f"SRID=4326;LINESTRING({wkt_points})",
            "points": chunk,
        }
        for index, start in enumerate(range(0, len(points) - 1, edges_per_chunk))
        for chunk in (points[start : start + edges_per_chunk + 1],)
        if len(chunk) >= 2
        for wkt_points in (
            ",".join([f"{longitude} {latitude}" for latitude, longitude in chunk]),
        )
    ]
