def adaptive_avg_pool2d(self: list[int], out: list[int]):
    if len(out) != 2:
        raise AssertionError(f"Expected out to have length 2, but got {len(out)}")
    ndim = len(self)
    if not (ndim == 3 or ndim == 4):
        raise AssertionError(
            f"Expected self to have length 3 or 4, but got {len(self)}"
        )
    if self[1] == 0 or self[2] == 0 or self[ndim - 1] == 0:
        # this always raises, the loop only finds the first empty dimension
        for i in range(1, ndim):
            if self[i] == 0:
                raise AssertionError(f"Expected self[{i}] to be non-zero, but got 0")

    if ndim == 3:
        return [self[0], out[0], out[1]]
    return [self[0], self[1], out[0], out[1]]
