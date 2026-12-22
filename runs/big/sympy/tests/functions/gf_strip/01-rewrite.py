def gf_strip(f: dup[MPZ]) -> dup[MPZ]:
    """
    Remove leading zeros from ``f``.


    Examples
    ========

    >>> from sympy.polys.galoistools import gf_strip

    >>> gf_strip([0, 0, 0, 3, 0, 1])
    [3, 0, 1]

    """
    if not f or f[0]:
        return f

    if not f[-1] and not any(f):
        return []

    # There is a nonzero coefficient, so the loop stops.
    k = 1

    while not f[k]:
        k += 1

    return f[k:]
