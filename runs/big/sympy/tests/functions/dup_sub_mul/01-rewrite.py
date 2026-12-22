def dup_sub_mul(f: dup[Er], g: dup[Er], h: dup[Er], K: Domain[Er]) -> dup[Er]:
    """
    Returns ``f - g*h`` where ``f, g, h`` are in ``K[x]``.

    Examples
    ========

    >>> from sympy.polys import ring, ZZ
    >>> R, x = ring("x", ZZ)

    >>> R.dup_sub_mul(x**2 - 1, x - 2, x + 2)
    3

    """
    n, m = len(g), len(h)

    if not n or not m or not g[0] or not h[0] or (n >= 12 and m >= 12):
        return dup_sub(f, dup_mul(g, h, K), K)

    # The product has n + m - 1 coefficients: subtract it row by row.
    k = len(f) - (n + m - 1)

    if k < 0:
        r = [K.zero]*-k + f
        i = 0
    else:
        r = f[:]
        i = k

    if n > m:
        g, h = h, g

    for a in g:
        if a:
            j = i
            for b in h:
                r[j] -= a*b
                j += 1
        i += 1

    if k:
        return r
    else:
        return dup_strip(r, K)
