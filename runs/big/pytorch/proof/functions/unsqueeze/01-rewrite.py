def unsqueeze(li: list[int], dim: int):
    dim_ = dim + len(li) + 1 if dim < 0 else dim
    out = [size for size in li]
    out.insert(dim_ if 0 <= dim_ <= len(li) else maybe_wrap_dim(dim, len(li) + 1), 1)
    return out
