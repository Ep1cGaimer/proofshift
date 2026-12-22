def pooling_output_shape_pad_lr(
    inputSize: int,
    kernelSize: int,
    pad_l: int,
    pad_r: int,
    stride: int,
    dilation: int,
    ceil_mode: bool,
):
    # the distance between the first and the last place of the kernel
    span = (
        inputSize
        + pad_l
        + pad_r
        - dilation * (kernelSize - 1)
        - 1
    )
    if ceil_mode:
        # div_rtn is plain ``//``
        steps = (span + stride - 1) // stride
        # the last pooling has to start inside the input or the left padding
        if steps * stride >= inputSize + pad_l:
            return steps
        return steps + 1
    return span // stride + 1
