"""A test for the pull request, for the end of tests/generic/test_image_xobject.py. Vivek decides whether it goes in."""


@pytest.mark.parametrize("bits", [1, 2, 4, 8])
@pytest.mark.parametrize("scale", [False, True])
@pytest.mark.parametrize(
    "size",
    [
        (523, 7),  # Unpacked sample by sample.
        (523, 70),  # Large enough to unpack whole rows.
    ],
)
def test_bits2byte__small_and_large_images(size: tuple[int, int], scale: bool, bits: int) -> None:
    """Every sample ends up in its own byte, and the padding at the end of each row is dropped."""
    width, height = size
    samples = [[(x * 7 + y) % 2**bits for x in range(width)] for y in range(height)]
    data = b""
    for row in samples:
        packed = "".join(f"{sample:0{bits}b}" for sample in row)
        packed += "1" * (-len(packed) % 8)  # Padding, which must not show up in the result.
        data += int(packed, 2).to_bytes(len(packed) // 8, "big")

    factor = 255 // (2**bits - 1) if scale else 1
    expected = bytes(sample * factor for row in samples for sample in row)
    assert bits2byte(data, size, bits, scale=scale) == expected
