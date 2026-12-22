def conv_forwards(
    input: list[int], weight: list[int], bias: Optional[list[int]], stride: list[int],
    padding: list[int], dilation: list[int], transposed: bool, output_padding: list[int], groups: int,
) -> list[int]:
    dim = len(input)
    dilations = len(dilation)
    output_paddings = len(output_padding)
    if not transposed and dilations == dim - 2 and (output_paddings == 0 or output_paddings == dilations):
        # the usual convolutions, written out
        if dim == 4:
            return [
                input[0],
                weight[0],
                (input[2] + 2 * padding[0] - dilation[0] * (weight[2] - 1) - 1) // stride[0] + 1,
                (input[3] + 2 * padding[1] - dilation[1] * (weight[3] - 1) - 1) // stride[1] + 1,
            ]
        if dim == 3:
            return [
                input[0],
                weight[0],
                (input[2] + 2 * padding[0] - dilation[0] * (weight[2] - 1) - 1) // stride[0] + 1,
            ]
        if dim == 5:
            return [
                input[0],
                weight[0],
                (input[2] + 2 * padding[0] - dilation[0] * (weight[2] - 1) - 1) // stride[0] + 1,
                (input[3] + 2 * padding[1] - dilation[1] * (weight[3] - 1) - 1) // stride[1] + 1,
                (input[4] + 2 * padding[2] - dilation[2] * (weight[4] - 1) - 1) // stride[2] + 1,
            ]

    output_size: list[int] = [input[0], weight[1] * groups if transposed else weight[0]]
    for d in range(2, dim):
        i = d - 2
        kernel = (dilation[i] if dilations > 0 else 1) * (weight[d] - 1) + 1
        extra = output_padding[i] if output_paddings > 0 else 0
        if transposed:
            output_size.append((input[d] - 1) * stride[i] - 2 * padding[i] + kernel + extra)
        else:
            output_size.append((input[d] + 2 * padding[i] - kernel) // stride[i] + 1)
    return output_size
