def _split_bytes(row: bytes, shifted: bytes) -> bytes:
    """Put the `shifted` value of every byte in front of it."""
    split = bytearray(2 * len(row))
    split[::2] = row.translate(shifted)
    split[1::2] = row
    return bytes(split)


def _unpack_rows(
    data: bytes, samples_per_row: int, rows: int, bits: int, factor: int
) -> bytearray:
    """
    Unpack all samples to one byte each, a whole row at a time.

    The bytes are split until there is one per sample, with the sample in its
    lowest bits. What is left above it is only cleared in the last step.
    """
    shifted_by_4 = bytes([value >> 4 for value in range(256)])
    shifted_by_2 = bytes([value >> 2 for value in range(256)])
    shifted_by_1 = bytes([value >> 1 for value in range(256)])
    mask = (1 << bits) - 1
    scaled = bytes([(value & mask) * factor for value in range(256)])

    samples = bytearray(samples_per_row * rows)
    bytes_per_row = (samples_per_row * bits + 7) // 8
    for y in range(rows):
        row = data[y * bytes_per_row : (y + 1) * bytes_per_row]
        if bits <= 4:
            row = _split_bytes(row, shifted_by_4)
        if bits <= 2:
            row = _split_bytes(row, shifted_by_2)
        if bits == 1:
            row = _split_bytes(row, shifted_by_1)
        # The last byte of a row may end with padding.
        samples[y * samples_per_row : (y + 1) * samples_per_row] = row[:samples_per_row].translate(scaled)
    return samples


def bits2byte(
    data: bytes,
    size: tuple[int, int],
    bits: int,
    colors: int = 1,
    scale: bool = False,
) -> bytes:
    # Number of samples per row = pixels per row * components per pixel.
    width, height = size
    samples_per_row = width * colors
    buffer_size = samples_per_row * height
    if buffer_size > get_configuration().image_maximum_buffer_size:
        raise LimitReachedError(
            f"Requested buffer size {buffer_size} exceeds limit of "
            f"{get_configuration().image_maximum_buffer_size}."
        )

    mask = (1 << bits) - 1
    # Scale a b-bit sample up to the full 0-255 range (e.g. 4-bit 15 -> 255)
    # when the output is consumed directly as color (RGB) rather than as a
    # palette index.
    factor = 255 // mask if scale and mask else 1

    required = height * ((samples_per_row * bits + 7) // 8)
    if len(data) < required:
        logger_warning("Image data is not rectangular. Adding padding.", source=__name__)
        data += b"\x00" * (required - len(data))

    # Building the lookup tables only pays off for larger images.
    if height >= 8 and samples_per_row >= 32 and buffer_size >= 4096:
        return bytes(_unpack_rows(data, samples_per_row, height, bits, factor))

    byte_buffer = bytearray(buffer_size)
    data_index = -1
    for y in range(height):
        bit = 0
        for x in range(samples_per_row):
            if bit:
                bit -= bits
            else:
                data_index += 1
                bit = 8 - bits
            byte_buffer[x + y * samples_per_row] = ((data[data_index] >> bit) & mask) * factor
    return bytes(byte_buffer)
