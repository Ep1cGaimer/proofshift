def select(self: list[int], dim: int, index: int):
    ndim = len(self)
    if ndim == 0:
        raise AssertionError("Cannot select from a 0-dimensional tensor")
    dim_ = dim + ndim if dim < 0 else dim
    if dim_ < 0 or dim_ >= ndim:
        maybe_wrap_dim(dim, ndim)  # raises
    size = self[dim]
    if index < -size or index >= size:
        raise AssertionError(
            f"Index {index} is out of bounds for dimension {dim_} with size {size}"
        )
    out: list[int] = []
    for i, elem in enumerate(self):
        if i != dim_:
            out.append(elem)
    return out
