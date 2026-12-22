def pooling_output_shape(
    inputSize: int, kernelSize: int, pad_l: int, stride: int, dilation: int, ceil_mode: bool
):
    if stride == 0:
        raise AssertionError("stride should not be zero")
    # pooling_output_shape_pad_lr with the same padding on both sides
    span = inputSize + 2 * pad_l - dilation * (kernelSize - 1) - 1
    if ceil_mode:
        steps = (span + stride - 1) // stride
        if steps * stride >= inputSize + pad_l:
            return steps
        return steps + 1
    return span // stride + 1
