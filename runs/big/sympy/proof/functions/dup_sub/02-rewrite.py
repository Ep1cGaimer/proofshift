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

    n, m = len(f), len(g)

    if n == m:
        h = [f[i] - g[i] for i in range(n)]
        return h if h[0] else dup_strip(h, K)

    if n > m:
        k = n - m

        if m > 8:
            t = f[k:]
            return f[:k] + [t[i] - g[i] for i in range(m)]

        h = f[:]

        for b in g:
            h[k] -= b
            k += 1

        return h

    k = m - n

    if n > 8:
        t = g[k:]
        return [-b for b in g[:k]] + [f[i] - t[i] for i in range(n)]

    h = [-b for b in g]

    for a in f:
        h[k] += a
        k += 1

    return h
