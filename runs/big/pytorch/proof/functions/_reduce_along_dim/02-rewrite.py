def _reduce_along_dim(self: list[int], dim: int, keepdim: bool):
    dim_ = dim + len(self) if dim < 0 else dim
    if dim_ < 0 or dim_ >= len(self):
        dim_ = maybe_wrap_dim(dim, len(self))
    out: list[int] = []
    for i, size in enumerate(self):
        if i != dim_ or keepdim:
            # a kept dimension has size 1 after the reduction
            out.append(size if i != dim_ else 1)
    return out
