def _unpack_columns(
    data: bytes, samples_per_row: int, rows: int, bits: int, factor: int
) -> bytearray:
    """
    Unpack samples of up to 8 bits to one byte each, column by column.

    The samples of a column share their position within a byte. This allows for
    converting them at once, with one lookup table per position.
    """
    samples = bytearray(samples_per_row * rows)
    mask = (1 << bits) - 1
    samples_per_byte = 8 // bits
    bytes_per_row = (samples_per_row * bits + 7) // 8
    for position in range(samples_per_byte):
        shift = 8 - bits - position * bits
        table = bytes([((value >> shift) & mask) * factor for value in range(256)])
        for x in range(position, samples_per_row, samples_per_byte):
            column = data[x // samples_per_byte : rows * bytes_per_row : bytes_per_row]
            samples[x::samples_per_row] = column.translate(table)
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
    if height >= 16 and samples_per_row >= 4 and buffer_size >= 4096:
        return bytes(_unpack_columns(data, samples_per_row, height, bits, factor))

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
