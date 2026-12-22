def dup_sub(f: dup[Er], g: dup[Er], K: Domain[Er]) -> dup[Er]:
    """
    Subtract dense polynomials in ``K[x]``.

    Examples
    ========

    >>> from sympy.polys import ring, ZZ
    >>> R, x = ring("x", ZZ)

    >>> R.dup_sub(x**2 - 1, x - 2)
    x**2 - x + 1

    """
    if not f:
        return [-b for b in g]
    if not g:
        return f

    k = len(f) - len(g)

    if k < 0:
        h = [-b for b in g]
        i = -k

        for a in f:
            h[i] += a
            i += 1

        return h

    h = f[:]
    i = k

    for b in g:
        h[i] -= b
        i += 1

    return h if k or h[0] else dup_strip(h, K)
