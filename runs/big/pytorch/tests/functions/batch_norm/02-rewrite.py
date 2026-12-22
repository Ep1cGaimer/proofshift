def batch_norm(
    input: list[int], weight: Optional[list[int]], bias: Optional[list[int]],
    running_mean: Optional[list[int]], running_var: Optional[list[int]],
    training: bool, momentum: float, eps: float, cudnn_enabled: bool,
):
    # written out for the usual (N, C), (N, C, L) and (N, C, H, W)
    ndim = len(input)
    if ndim == 4:
        return [input[0], input[1], input[2], input[3]]
    if ndim == 2:
        return [input[0], input[1]]
    if ndim == 3:
        return [input[0], input[1], input[2]]
    # a comprehension, because symbolic shape analysis can unroll it
    return [elem for elem in input]
