def flatten(input: list[int], start_dim: int, end_dim: int):
    ndim = len(input)
    start = start_dim + ndim if start_dim < 0 else start_dim
    end = end_dim + ndim if end_dim < 0 else end_dim
    if start < 0 or start >= ndim or end < 0 or end >= ndim:
        start = maybe_wrap_dim(start_dim, ndim)
        end = maybe_wrap_dim(end_dim, ndim)
    if start > end:
        raise AssertionError(f"Expected start_dim ({start}) <= end_dim ({end})")
    if ndim == 0:
        return [1]
    if start == end:
        # TODO: return self
        return [elem for elem in input]
    slice_numel = input[start]
    for i in range(start + 1, end + 1):
        slice_numel *= input[i]
    # TODO: use slicing when slice optimization has landed
    # slice_numel = multiply_integers(input[start_dim:end_dim - start_dim + 1])
    shape = [input[i] for i in range(start)]
    shape.append(slice_numel)
    for i in range(end + 1, ndim):
        shape.append(input[i])

    return shape
