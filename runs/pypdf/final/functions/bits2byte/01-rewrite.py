def _unpack_rows(
    data: bytes, samples_per_row: int, rows: int, bits: int, factor: int
) -> bytearray:
    """
    Unpack all samples to one byte each, with one step per row instead of one per sample.

    Every byte of a row holds the same number of samples. First unpack the first
    sample of each byte, then the second one, and so on.
    """
    samples = bytearray(samples_per_row * rows)
    bytes_per_row = (samples_per_row * bits + 7) // 8
    samples_per_byte = 8 // bits
    mask = (1 << bits) - 1
    for index in range(samples_per_byte):
        shift = 8 - bits * (index + 1)
        table = bytes([((value >> shift) & mask) * factor for value in range(256)])
        # The last byte of a row may end with padding.
        count = (samples_per_row - index + samples_per_byte - 1) // samples_per_byte
        for y in range(rows):
            samples[y * samples_per_row + index : (y + 1) * samples_per_row : samples_per_byte] = (
                data[y * bytes_per_row : y * bytes_per_row + count].translate(table)
            )
    return samples


def bits2byte(
    data: bytes,
    size: tuple[int, int],
    bits: int,
    colors: int = 1,
    scale: bool = False,
) -> bytes:
    # Number of samples per row = pixels per row * components per pixel.
    samples_per_row = size[0] * colors
    buffer_size = samples_per_row * size[1]
    if buffer_size > get_configuration().image_maximum_buffer_size:
        raise LimitReachedError(
            f"Requested buffer size {buffer_size} exceeds limit of {get_configuration().image_maximum_buffer_size}."
        )

    mask = (1 << bits) - 1
    # Scale a b-bit sample up to the full 0-255 range (e.g. 4-bit 15 -> 255)
    # when the output is consumed directly as color (RGB) rather than as a
    # palette index.
    factor = 255 // mask if scale and mask else 1

    required = size[1] * ((samples_per_row * bits + 7) // 8)
    if len(data) < required:
        logger_warning("Image data is not rectangular. Adding padding.", source=__name__)
        data += b"\x00" * (required - len(data))

    # Unpacking whole rows only pays off for larger images with at least 64 bytes per row.
    if required >= 4096 and size[1] >= 8 and required >= 64 * size[1]:
        return bytes(_unpack_rows(data, samples_per_row, size[1], bits, factor))

    byte_buffer = bytearray(buffer_size)
    data_index = 0
    bit = 8 - bits
    for y in range(size[1]):
        if bit != 8 - bits:
            data_index += 1
            bit = 8 - bits
        for x in range(samples_per_row):
            byte_buffer[x + y * samples_per_row] = (
                ((data[data_index] >> bit) & mask) * factor
            )
            bit -= bits
            if bit < 0:
                data_index += 1
                bit = 8 - bits
    return bytes(byte_buffer)
