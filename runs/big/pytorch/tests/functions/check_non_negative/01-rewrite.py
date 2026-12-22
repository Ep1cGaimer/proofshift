def check_non_negative(array: list[int]) -> bool:
    # True when there is a negative value. No early return from a loop here:
    # symbolic shape analysis cannot unroll that.
    if len(array) == 2:
        return array[0] < 0 or array[1] < 0
    # two-dimensional kernels are the usual case, min() is for all others
    return len(array) > 0 and min(array) < 0
