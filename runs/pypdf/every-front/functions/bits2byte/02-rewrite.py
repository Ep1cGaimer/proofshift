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

    byte_buffer = bytearray(buffer_size)
    mask = (1 << bits) - 1
    # Scale a b-bit sample up to the full 0-255 range (e.g. 4-bit 15 -> 255)
    # when the output is consumed directly as color (RGB) rather than as a
    # palette index.
    factor = 255 // mask if scale and mask else 1

    required = height * ((samples_per_row * bits + 7) // 8)
    if len(data) < required:
        logger_warning("Image data is not rectangular. Adding padding.", source=__name__)
        data += b"\x00" * (required - len(data))

    # The lookup tables below only pay off for larger images.
    if height < 16 or samples_per_row < 4 or buffer_size < 4096:
        data_index = -1
        for y in range(height):
            bit = 0
            for x in range(samples_per_row):
                if not bit:
                    data_index += 1
                    byte = data[data_index]
                    bit = 8
                bit -= bits
                byte_buffer[x + y * samples_per_row] = ((byte >> bit) & mask) * factor
        return bytes(byte_buffer)

    # All samples of a column share their position within a byte. This allows for
    # converting a whole column at once, with one lookup table per position.
    samples_per_byte = 8 // bits
    for position in range(samples_per_byte):
        shift = 8 - bits - position * bits
        table = bytes([((value >> shift) & mask) * factor for value in range(256)])
        for x in range(position, samples_per_row, samples_per_byte):
            column = data[x // samples_per_byte : required : required // height]
            byte_buffer[x::samples_per_row] = column.translate(table)
    # Do not hold these while the result is copied.
    table = column = b""
    return bytes(byte_buffer)
