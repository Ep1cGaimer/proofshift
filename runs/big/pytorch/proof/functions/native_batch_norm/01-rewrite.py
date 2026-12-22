def native_batch_norm(
    input: list[int],
    weight: Optional[list[int]],
    bias: Optional[list[int]],
    running_mean: Optional[list[int]],
    running_var: Optional[list[int]],
    training: bool,
) -> tuple[list[int], list[int], list[int]]:
    _size = [input[1] if training else 0]
    # A comprehension and not ``list(input)`` or a slice: symbolic shape
    # analysis unrolls this loop, but it cannot see through a list copy, and
    # the output would lose its shape.
    return [size for size in input], _size, _size
