def gf_sub(f: dup[MPZ], g: dup[MPZ], p: MPZ, K: Domain[MPZ]) -> dup[MPZ]:
    """
    Subtract polynomials in ``GF(p)[x]``.

    Examples
    ========

    >>> from sympy.polys.domains import ZZ
    >>> from sympy.polys.galoistools import gf_sub

    >>> gf_sub([3, 2, 4], [2, 2, 2], 5, ZZ)
    [1, 0, 2]

    """
    if not g:
        return f
    if not f:
        return [-b % p for b in g]

    n, m = len(f), len(g)

    if n == m:
        h = [(f[i] - g[i]) % p for i in range(n)]
        return h if h[0] else gf_strip(h)

    if n > m:
        k = n - m
        t = f[k:]
        return f[:k] + [(t[i] - g[i]) % p for i in range(m)]
    else:
        k = m - n
        t = g[k:]
        return [-b % p for b in g[:k]] + [(f[i] - t[i]) % p for i in range(n)]
