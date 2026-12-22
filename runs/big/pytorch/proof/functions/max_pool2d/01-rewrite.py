def max_pool2d(
    input: list[int], kernel_size: list[int], stride: list[int],
    padding: list[int], dilation: list[int], ceil_mode: bool,
):
    length = len(kernel_size)
    if not (length == 1 or length == 2):
        raise AssertionError(
            "max_pool2d: kernel_size must either be a single int, or a tuple of two ints"
        )
    # the last item is the width, also when there is only one for both
    kH = kernel_size[0]
    kW = kernel_size[length - 1]

    length = len(stride)
    if not (length == 0 or length == 1 or length == 2):
        raise AssertionError(
            "max_pool2d: stride must either be omitted, a single int, or a tuple of two ints"
        )
    # an empty stride means the kernel size
    dH = stride[0] if length > 0 else kH
    dW = stride[length - 1] if length > 0 else kW

    length = len(padding)
    if not (length == 1 or length == 2):
        raise AssertionError(
            "max_pool2d: padding must either be a single int, or a tuple of two ints"
        )
    padH = padding[0]
    padW = padding[length - 1]

    length = len(dilation)
    if not (length == 1 or length == 2):
        raise AssertionError(
            "max_pool2d: dilation must be either a single int, or a tuple of two ints"
        )
    dilationH = dilation[0]
    dilationW = dilation[length - 1]

    ndim = len(input)
    if not (ndim == 3 or ndim == 4):
        raise AssertionError(f"Expected input length 3 or 4, but got {len(input)}")

    nInputPlane = input[-3]
    inputHeight = input[-2]
    inputWidth = input[-1]

    if dH == 0 or dW == 0:
        raise AssertionError("stride should not be zero")
    if ceil_mode:
        outputHeight = pooling_output_shape(inputHeight, kH, padH, dH, dilationH, ceil_mode)
        outputWidth = pooling_output_shape(inputWidth, kW, padW, dW, dilationW, ceil_mode)
    else:
        outputHeight = (inputHeight + 2 * padH - dilationH * (kH - 1) - 1) // dH + 1
        outputWidth = (inputWidth + 2 * padW - dilationW * (kW - 1) - 1) // dW + 1

    if (
        kH <= 0 or kW <= 0
        or dH < 0 or dW < 0
        or dilationH <= 0 or dilationW <= 0
        or kH // 2 < padH or kW // 2 < padW
        or outputHeight < 1 or outputWidth < 1
        or nInputPlane == 0 or inputHeight == 0 or inputWidth == 0
    ):
        # pool2d_shape_check has the error messages, so it only runs when one of
        # its checks is about to fail
        pool2d_shape_check(
            input, kH, kW, dH, dW, padH, padW, dilationH, dilationW,
            nInputPlane, inputHeight, inputWidth, outputHeight, outputWidth,
        )

    if ndim == 3:
        return [nInputPlane, outputHeight, outputWidth]
    return [input[0], nInputPlane, outputHeight, outputWidth]
