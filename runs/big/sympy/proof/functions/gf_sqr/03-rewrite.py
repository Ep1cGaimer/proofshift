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
    n = len(f)

    if not n:
        return []

    dh = 2 * n - 1
    h = [K.zero] * dh

    for i in range(0, n):
        coeff = K.zero

        for j in range(0, (i + 1) // 2):
            coeff += f[j] * f[i - j]

        coeff += coeff

        if not i & 1:
            elem = f[i // 2]
            coeff += elem * elem

        h[i] = coeff % p

    for i in range(n, dh):
        coeff = K.zero

        for j in range(i - n + 1, (i + 1) // 2):
            coeff += f[j] * f[i - j]

        coeff += coeff

        if not i & 1:
            elem = f[i // 2]
            coeff += elem * elem

        h[i] = coeff % p

    return gf_strip(h)
