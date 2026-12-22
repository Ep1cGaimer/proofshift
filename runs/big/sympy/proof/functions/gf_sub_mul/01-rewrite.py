def gf_sub_mul(
    f: dup[MPZ], g: dup[MPZ], h: dup[MPZ], p: MPZ, K: Domain[MPZ]
) -> dup[MPZ]:
    """
    Compute ``f - g*h`` where ``f``, ``g``, ``h`` in ``GF(p)[x]``.

    Examples
    ========

    >>> from sympy.polys.domains import ZZ
    >>> from sympy.polys.galoistools import gf_sub_mul

    >>> gf_sub_mul([3, 2, 4], [2, 2, 2], [1, 4], 5, ZZ)
    [3, 3, 2, 1]

    """
    n, m = len(g), len(h)

    if (not n or not m or not g[0]*h[0] % p or (n >= 12 and m >= 12)):
        return gf_sub(f, gf_mul(g, h, p, K), p, K)

    # The product has n + m - 1 coefficients: subtract it row by row.
    k = len(f) - (n + m - 1)

    if k > 0:
        r = f[k:]
    else:
        r = [K.zero]*-k + f

    if n > m:
        g, h = h, g

    i = 0

    for a in g:
        if a:
            j = i
            for b in h:
                r[j] -= a*b
                j += 1
        i += 1

    r = [a % p for a in r]

    if k > 0:
        return f[:k] + r
    elif k or r[0]:
        return r
    else:
        return gf_strip(r)
