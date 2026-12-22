def gf_sqr(f: dup[MPZ], p: MPZ, K: Domain[MPZ]) -> dup[MPZ]:
    """
    Square polynomials in ``GF(p)[x]``.

    Examples
    ========

    >>> from sympy.polys.domains import ZZ
    >>> from sympy.polys.galoistools import gf_sqr

    >>> gf_sqr([3, 2, 4], 5, ZZ)
    [4, 2, 3, 1, 1]

    """
    df = len(f) - 1

    dh = 2 * df
    h = [K.zero] * (dh + 1)
    r = list(reversed(f))

    for i in range(0, dh + 1):
        jmin = max(0, i - df)
        n = min(i, df) - jmin + 1
        m = n // 2
        k = df - i + jmin

        coeff = K.zero

        for a, b in zip(f[jmin:jmin + m], r[k:k + m]):
            coeff += a * b

        coeff += coeff

        if n & 1:
            elem = f[jmin + m]
            coeff += elem * elem

        h[i] = coeff % p

    return gf_strip(h)
