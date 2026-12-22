def transpose(self: list[int], dim0: int, dim1: int):
    ndims = len(self)
    if dim0 < 0 or dim0 >= ndims:
        dim0 = maybe_wrap_dim(dim0, ndims)
    if dim1 < 0 or dim1 >= ndims:
        dim1 = maybe_wrap_dim(dim1, ndims)
    # A comprehension and not ``list(self)`` or a slice: symbolic shape
    # analysis unrolls this loop, but it cannot see through a list copy, and
    # the output would lose its shape.

    out = [size for size in self]
    if dim0 != dim1:
        out[dim0] = self[dim1]
        out[dim1] = self[dim0]
    return out
