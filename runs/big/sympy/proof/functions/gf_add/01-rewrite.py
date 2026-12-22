def gf_add(f: dup[MPZ], g: dup[MPZ], p: MPZ, K: Domain[MPZ]) -> dup[MPZ]:
    """
    Add polynomials in ``GF(p)[x]``.

    Examples
    ========

    >>> from sympy.polys.domains import ZZ
    >>> from sympy.polys.galoistools import gf_add

    >>> gf_add([3, 2, 4], [2, 2, 2], 5, ZZ)
    [4, 1]

    """
    if not f:
        return g
    if not g:
        return f

    n, m = len(f), len(g)

    if n == m:
        h = [(f[i] + g[i]) % p for i in range(n)]
        return h if h[0] else gf_strip(h)

    if n > m:
        k = n - m
        t = f[k:]
        return f[:k] + [(t[i] + g[i]) % p for i in range(m)]
    else:
        k = m - n
        t = g[k:]
        return g[:k] + [(f[i] + t[i]) % p for i in range(n)]
