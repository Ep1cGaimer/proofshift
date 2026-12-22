def native_layer_norm(
    input: list[int], normalized_shape: list[int]
) -> tuple[list[int], list[int], list[int]]:
    unreduced = len(input) - len(normalized_shape)
    if unreduced < 0:
        raise AssertionError(
            f"Expected len(input) ({len(input)}) >= len(normalized_shape) ({len(normalized_shape)})"
        )
    out: list[int] = []
    reduction_shape: list[int] = []
    for size in input:
        out.append(size)
        reduction_shape.append(size if unreduced > 0 else 1)
        unreduced -= 1
    return out, reduction_shape, reduction_shape
