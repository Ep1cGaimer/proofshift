def gf_trunc(f: dup[MPZ], p: MPZ) -> dup[MPZ]:
    """
    Reduce all coefficients modulo ``p``.

    Examples
    ========

    >>> from sympy.polys.galoistools import gf_trunc

    >>> gf_trunc([7, -2, 3], 5)
    [2, 3, 3]

    """
    h = [a % p for a in f]

    if not h or h[0]:
        return h

    return gf_strip(h)
