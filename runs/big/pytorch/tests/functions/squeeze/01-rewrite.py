def squeeze(li: list[int], dim: int):
    dim_ = dim + len(li) if dim < 0 else dim
    if dim_ < 0 or dim_ >= len(li):
        dim_ = maybe_wrap_dim(dim, len(li))

    out: list[int] = []
    for i, size in enumerate(li):
        if i != dim_ or size != 1:
            out.append(size)
    return out
