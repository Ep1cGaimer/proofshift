def conv2d(
    input: list[int], weight: list[int], bias: Optional[list[int]], stride: list[int],
    padding: list[int], dilation: list[int], groups: int,
):
    if len(weight) != 4:
        raise AssertionError(f"Expected 4D weight for conv2d, got {len(weight)}D")
    if len(input) != 4:
        raise AssertionError(f"Expected 4D input for conv2d, got {len(input)}D")
    # check_shape_forward has the error messages, so it only runs when needed
    if (len(stride) != 2 or len(padding) != 2 or len(dilation) != 2 or groups == 0 or weight[0] < groups or weight[0] % groups != 0 or input[1] != weight[1] * groups
        or padding[0] < 0 or padding[1] < 0 or stride[0] <= 0 or stride[1] <= 0 or (bias is not None and not (len(bias) == 1 and bias[0] == weight[0]))
        or input[2] + 2 * padding[0] <= dilation[0] * (weight[2] - 1) or input[3] + 2 * padding[1] <= dilation[1] * (weight[3] - 1)):
        check_shape_forward(input, weight, bias, stride, padding, dilation, groups)
    return [input[0], weight[0], (input[2] + 2 * padding[0] - dilation[0] * (weight[2] - 1) - 1) // stride[0] + 1, (input[3] + 2 * padding[1] - dilation[1] * (weight[3] - 1) - 1) // stride[1] + 1]
