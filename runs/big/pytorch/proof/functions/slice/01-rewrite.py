def slice(
    self: list[int], dim: int, start: Optional[int], end: Optional[int], step: int
):
    ndim = len(self)
    if ndim == 0:
        raise AssertionError("Cannot slice a 0-dimensional tensor")
    if dim < -ndim or dim >= ndim:
        maybe_wrap_dim(dim, ndim)  # raises
    start_val = start if start is not None else 0
    end_val = end if end is not None else 9223372036854775807
    if step <= 0:
        raise AssertionError(f"Expected step > 0, but got {step}")
    size = self[dim]
    if start_val == 9223372036854775807:
        start_val = 0
    if start_val < 0:
        start_val = start_val + size if start_val + size > 0 else 0
    elif start_val > size:
        start_val = size
    if end_val < 0:
        end_val += size
    if end_val < start_val:
        end_val = start_val
    elif end_val > size:
        end_val = size
    # a comprehension, because symbolic shape analysis can unroll it
    out = [elem for elem in self]
    out[dim] = (end_val - start_val + step - 1) // step
    return out
