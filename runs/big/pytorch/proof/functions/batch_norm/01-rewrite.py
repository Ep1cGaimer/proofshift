def batch_norm(
    input: list[int],
    weight: Optional[list[int]],
    bias: Optional[list[int]],
    running_mean: Optional[list[int]],
    running_var: Optional[list[int]],
    training: bool,
    momentum: float,
    eps: float,
    cudnn_enabled: bool,
):
    # A comprehension and not ``list(input)`` or a slice: symbolic shape
    # analysis unrolls this loop, but it cannot see through a list copy, and
    # the output would lose its shape.
    return [elem for elem in input]
