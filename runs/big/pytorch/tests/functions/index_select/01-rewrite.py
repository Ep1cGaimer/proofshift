def index_select(self: list[int], dim: int, index: list[int]):
    ndim = len(self)
    if dim < 0 or dim >= ndim:
        dim = maybe_wrap_dim(dim, ndim)
    if len(index) > 1:
        raise AssertionError(f"Expected len(index) <= 1, but got {len(index)}")
    # A comprehension and not ``list(self)`` or a slice: symbolic shape
    # analysis unrolls this loop, but it cannot see through a list copy, and
    # the output would lose its shape.
    result_size = [size for size in self]
    if ndim > 0:
        # an index without dimensions selects one element
        result_size[dim] = index[0] if len(index) == 1 else 1
    # a tensor without dimensions stays as it is, whatever the index

    return result_size
