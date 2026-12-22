def gf_from_dict(f: dict[int, MPZ], p: MPZ, K: Domain[MPZ]) -> dup[MPZ]:
    """
    Create a ``GF(p)[x]`` polynomial from a dict.

    Examples
    ========

    >>> from sympy.polys.domains import ZZ
    >>> from sympy.polys.galoistools import gf_from_dict

    >>> gf_from_dict({10: ZZ(4), 4: ZZ(33), 0: ZZ(-1)}, 5, ZZ)
    [4, 0, 0, 0, 0, 0, 3, 0, 0, 0, 4]

    """
    n = max(f)

    if n < 0:
        return []

    h: dup[MPZ] = [K.zero % p]*(n + 1)

    for k, a in f.items():
        if k >= 0:
            h[n - k] = a % p

    if h[0]:
        return h

    return gf_strip(h)
