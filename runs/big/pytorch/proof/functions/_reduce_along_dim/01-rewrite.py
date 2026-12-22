def _reduce_along_dim(self: list[int], dim: int, keepdim: bool):
    ndim = len(self)
    reduced = dim + ndim if dim < 0 else dim
    if reduced < 0 or reduced >= ndim:
        reduced = maybe_wrap_dim(dim, ndim)
    out: list[int] = []
    for i, self_dim in enumerate(self):
        if i != reduced:
            out.append(self_dim)
        elif keepdim:
            out.append(1)
    return out
