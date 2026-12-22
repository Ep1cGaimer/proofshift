def gf_from_int_poly(f: dup[MPZ], p: MPZ) -> dup[MPZ]:
    """
    Create a ``GF(p)[x]`` polynomial from ``Z[x]``.

    Examples
    ========

    >>> from sympy.polys.galoistools import gf_from_int_poly

    >>> gf_from_int_poly([7, -2, 3], 5)
    [2, 3, 3]

    """
    h = [a % p for a in f]

    if not h or h[0]:
        return h

    return gf_strip(h)
