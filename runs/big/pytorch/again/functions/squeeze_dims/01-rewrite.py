def squeeze_dims(li: list[int], dims: list[int]):
    if len(dims) == 0:
        return li
    ndim = len(li)
    for dim in dims:
        # -ndim to ndim - 1 is fine; the rest raises, except for scalars
        if dim < -ndim or dim >= ndim:
            maybe_wrap_dim(dim, ndim)

    result: list[int] = []
    for i, size in enumerate(li):
        if size != 1 or (i not in dims and i - ndim not in dims):
            result.append(size)
    return result
