def conv1d(
    input: list[int], weight: list[int], bias: Optional[list[int]], stride: list[int],
    padding: list[int], dilation: list[int], groups: int,
):
    if len(weight) != 3:
        raise AssertionError(f"Expected 3D weight for conv1d, got {len(weight)}D")
    if len(input) != 3:
        raise AssertionError(f"Expected 3D input for conv1d, got {len(input)}D")
    # check_shape_forward has the error messages, so it only runs when needed
    if (len(stride) != 1 or len(padding) != 1 or len(dilation) != 1 or groups == 0 or weight[0] < groups or weight[0] % groups != 0 or input[1] != weight[1] * groups
        or padding[0] < 0 or stride[0] <= 0 or (bias is not None and not (len(bias) == 1 and bias[0] == weight[0]))
        or input[2] + 2 * padding[0] <= dilation[0] * (weight[2] - 1)):
        check_shape_forward(input, weight, bias, stride, padding, dilation, groups)
    return [input[0], weight[0], (input[2] + 2 * padding[0] - dilation[0] * (weight[2] - 1) - 1) // stride[0] + 1]
