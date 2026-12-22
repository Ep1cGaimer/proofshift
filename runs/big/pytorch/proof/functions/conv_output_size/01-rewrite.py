def conv_output_size(
    input_size: list[int], weight_size: list[int], bias: Optional[list[int]],
    stride: list[int], padding: list[int], dilation: list[int], groups: int,
):
    # check_shape_forward has the error messages, so it only runs when needed
    dim = len(input_size)
    if (
        len(weight_size) != dim
        or len(stride) != dim - 2
        or len(padding) != dim - 2
        or len(dilation) != dim - 2
        or groups == 0
        or weight_size[0] < groups
        or weight_size[0] % groups != 0
        or input_size[1] != weight_size[1] * groups
        or (bias is not None and not (len(bias) == 1 and bias[0] == weight_size[0]))
    ):
        check_shape_forward(input_size, weight_size, bias, stride, padding, dilation, groups)
    output_size: list[int] = [input_size[0], weight_size[0]]
    for i in range(dim - 2):
        step = stride[i]
        pad = padding[i]
        rest = input_size[i + 2] + 2 * pad - dilation[i] * (weight_size[i + 2] - 1) - 1
        if rest < 0 or step <= 0 or pad < 0:
            check_shape_forward(input_size, weight_size, bias, stride, padding, dilation, groups)
        output_size.append(rest // step + 1)
    # this is not handling transposed convolution yet
    return output_size
