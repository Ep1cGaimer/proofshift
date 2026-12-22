def conv3d(
    input: list[int], weight: list[int], bias: Optional[list[int]], stride: list[int],
    padding: list[int], dilation: list[int], groups: int,
):
    if len(weight) != 5:
        raise AssertionError(f"Expected 5D weight for conv3d, got {len(weight)}D")
    if len(input) != 5:
        raise AssertionError(f"Expected 5D input for conv3d, got {len(input)}D")
    # check_shape_forward has the error messages, so it only runs when needed
    if (len(stride) != 3 or len(padding) != 3 or len(dilation) != 3 or groups == 0 or weight[0] < groups or weight[0] % groups != 0 or input[1] != weight[1] * groups
        or padding[0] < 0 or padding[1] < 0 or padding[2] < 0 or stride[0] <= 0 or stride[1] <= 0 or stride[2] <= 0 or (bias is not None and not (len(bias) == 1 and bias[0] == weight[0]))
        or input[2] + 2 * padding[0] <= dilation[0] * (weight[2] - 1) or input[3] + 2 * padding[1] <= dilation[1] * (weight[3] - 1) or input[4] + 2 * padding[2] <= dilation[2] * (weight[4] - 1)):
        check_shape_forward(input, weight, bias, stride, padding, dilation, groups)
    return [input[0], weight[0], (input[2] + 2 * padding[0] - dilation[0] * (weight[2] - 1) - 1) // stride[0] + 1, (input[3] + 2 * padding[1] - dilation[1] * (weight[3] - 1) - 1) // stride[1] + 1, (input[4] + 2 * padding[2] - dilation[2] * (weight[4] - 1) - 1) // stride[2] + 1]
