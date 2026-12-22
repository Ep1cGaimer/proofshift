def gf_monic(f: dup[MPZ], p: MPZ, K: Domain[MPZ]) -> tuple[MPZ, dup[MPZ]]:
    """
    Compute LC and a monic polynomial in ``GF(p)[x]``.

    Examples
    ========

    >>> from sympy.polys.domains import ZZ
    >>> from sympy.polys.galoistools import gf_monic

    >>> gf_monic(ZZ.map([3, 2, 4]), 5, ZZ)
    (3, [1, 4, 3])

    """
    if not f:
        return K.zero, []

    lc = f[0]

    if lc == 1:
        return lc, list(f)

    if p and K.gcd(lc, p) == 1:
        inv = pow(lc, -1, p)
    else:
        inv = K.invert(lc, p)

    if not inv:
        return lc, []

    return lc, [inv*a % p for a in f]
