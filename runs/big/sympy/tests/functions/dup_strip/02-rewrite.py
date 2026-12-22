def dup_strip(f: dup[Er], K: Domain[Er] | None = None) -> dup[Er]:
    """
    Remove leading zeros from ``f`` in ``K[x]``.

    Examples
    ========

    >>> from sympy import ZZ
    >>> from sympy.polys.densebasic import dup_strip

    >>> dup_strip([0, 0, 1, 2, 3, 0], ZZ)
    [1, 2, 3, 0]

    """
    if not f or f[0]:
        return f

    if not f[-1] and not any(f):
        return []

    # There is a nonzero coefficient, so the loop stops.
    i = 1

    while not f[i]:
        i += 1

    return f[i:]
