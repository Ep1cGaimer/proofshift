def permute(input: list[int], dims: list[int]):
    ndim = len(dims)
    if len(input) != ndim:
        raise AssertionError(f"Expected len(input) ({len(input)}) == len(dims) ({ndim})")
    seen_dims: list[int] = []
    newSizes: list[int] = []
    repeated = False
    for dim in dims:
        dim_ = maybe_wrap_dim(dim, ndim) if dim < 0 or dim >= ndim else dim
        repeated = repeated or dim_ in seen_dims
        seen_dims.append(dim_)
        newSizes.append(input[dim_])
    if repeated:
        # this always raises, the loops only find the first repeated dimension
        for i in range(1, ndim):
            for j in range(i):
                if seen_dims[i] == seen_dims[j]:
                    raise AssertionError(f"Repeated dimension {seen_dims[i]} in permute dimensions")
    return newSizes
