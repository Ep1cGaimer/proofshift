def bits2byte(
    data: bytes,
    size: tuple[int, int],
    bits: int,
    colors: int = 1,
    scale: bool = False,
) -> bytes:
    configuration = get_configuration()

    # Number of samples per row = pixels per row * components per pixel.
    samples_per_row = size[0] * colors
    buffer_size = samples_per_row * size[1]
    if buffer_size > configuration.image_maximum_buffer_size:
        raise LimitReachedError(
            f"Requested buffer size {buffer_size} exceeds limit of {configuration.image_maximum_buffer_size}."
        )

    byte_buffer = bytearray(buffer_size)
    mask = (1 << bits) - 1
    # Scale a b-bit sample up to the full 0-255 range (e.g. 4-bit 15 -> 255)
    # when the output is consumed directly as color (RGB) rather than as a
    # palette index.
    factor = 255 // mask if scale and mask else 1

    bytes_per_row = (samples_per_row * bits + 7) // 8
    required = size[1] * bytes_per_row
    if (length := len(data)) < required:
        logger_warning("Image data is not rectangular. Adding padding.", source=__name__)
        data += b"\x00" * (required - length)

    # Split every byte into two halves until each byte holds a single sample.
    samples = bytearray(data[:required])
    width = 8
    while width > bits:
        width //= 2
        high = samples.translate(bytes([value >> width for value in range(256)]))
        low = samples.translate(bytes([value & ((1 << width) - 1) for value in range(256)]))
        samples = bytearray(2 * len(samples))
        samples[::2] = high
        samples[1::2] = low
    if factor != 1:
        samples = samples.translate(bytes([(value & mask) * factor for value in range(256)]))

    # Rows start at a byte boundary, so drop the unused samples at the end of each row.
    unpacked_per_row = bytes_per_row * (8 // bits)
    for y in range(size[1]):
        start = y * unpacked_per_row
        byte_buffer[y * samples_per_row : (y + 1) * samples_per_row] = samples[start : start + samples_per_row]
    return bytes(byte_buffer)
