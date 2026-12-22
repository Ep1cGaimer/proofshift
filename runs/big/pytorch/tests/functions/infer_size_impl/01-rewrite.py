def infer_size_impl(shape: list[int], numel: int) -> list[int]:
    newsize = 1
    infer_dim = -1
    for dim, size in enumerate(shape):
        if size >= 0:
            newsize *= size
        elif size != -1:
            raise AssertionError("invalid shape dimensions")
        elif infer_dim >= 0:
            raise AssertionError("only one dimension can be inferred")
        else:
            infer_dim = dim
    if numel != newsize:
        # the sizes only fit when the rest goes into the inferred dimension
        if infer_dim < 0 or newsize <= 0 or numel % newsize != 0:
            raise AssertionError("invalid shape")
    # a comprehension, because symbolic shape analysis can unroll it
    out = [size for size in shape]
    if infer_dim >= 0:
        out[infer_dim] = numel // newsize
    return out
