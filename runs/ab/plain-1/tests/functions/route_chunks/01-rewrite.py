def _signed_text(value: int) -> str:
    value = value << 1 if value >= 0 else ~(value << 1)
    text = ""
    while value >= 32:
        text += chr((value & 31) + 95)
        value >>= 5
    return text + chr(value + 63)


def _number_ends(encoded: str) -> tuple[list[int], list[int]] | None:
    """The numbers in a polyline text and the offset where each one ends.

    Gives None for text that a polyline encoder would not have written.
    """
    if not encoded.isascii():
        return None
    values: list[int] = []
    ends: list[int] = []
    add_value = values.append
    add_end = ends.append
    result = 0
    shift = 0
    for offset, code in enumerate(encoded.encode(), 1):
        if code >= 95:
            if code > 126 or shift > 30:
                return None
            result |= (code - 95) << shift
            shift += 5
        else:
            if code < 64 and (code < 63 or shift):
                return None
            result |= (code - 63) << shift
            add_value(~(result >> 1) if result & 1 else result >> 1)
            add_end(offset)
            result = 0
            shift = 0
    if shift or len(values) & 1:
        return None
    return values, ends


def route_chunks(name: str, encoded: str, edges_per_chunk: int) -> list[Chunk]:
    chunks: list[Chunk] = []
    numbers = _number_ends(encoded)
    points: list[tuple[float, float]] = []
    heads: list[tuple[int, int]] = []
    if numbers is None:
        points = polyline.decode(encoded)
    else:
        row = 0
        column = 0
        steps = iter(numbers[0])
        for row_step, column_step in zip(steps, steps, strict=True):
            row += row_step
            column += column_step
            heads.append((row, column))
            points.append((row / 100000.0, column / 100000.0))
    texts = [f"{longitude} {latitude}" for latitude, longitude in points]
    sha256 = hashlib.sha256
    size = len(points)
    for index, start in enumerate(range(0, size - 1, edges_per_chunk)):
        stop = min(start + edges_per_chunk + 1, size)
        chunk = points[start:stop]
        if numbers is None:
            chunk_text = polyline.encode(chunk, 5)
        else:
            ends = numbers[1]
            row, column = heads[start]
            chunk_text = (
                _signed_text(row)
                + _signed_text(column)
                + encoded[ends[2 * start + 1] : ends[2 * stop - 1]]
            )
        chunks.append({
            "segment_hash": sha256(f"demo:{name}:{index}".encode()).hexdigest(),
            "encoded_polyline": chunk_text,
            "wkt": f"SRID=4326;LINESTRING({','.join(texts[start:stop])})",
            "points": chunk,
        })
    return chunks
