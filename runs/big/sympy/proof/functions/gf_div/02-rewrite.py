def gf_div(
    f: dup[MPZ], g: dup[MPZ], p: MPZ, K: Domain[MPZ]
) -> tuple[dup[MPZ], dup[MPZ]]:
    """
    Division with remainder in ``GF(p)[x]``.

    Given univariate polynomials ``f`` and ``g`` with coefficients in a
    finite field with ``p`` elements, returns polynomials ``q`` and ``r``
    (quotient and remainder) such that ``f = q*g + r``.

    Consider polynomials ``x**3 + x + 1`` and ``x**2 + x`` in GF(2)::

       >>> from sympy.polys.domains import ZZ
       >>> from sympy.polys.galoistools import gf_div, gf_add_mul

       >>> gf_div(ZZ.map([1, 0, 1, 1]), ZZ.map([1, 1, 0]), 2, ZZ)
       ([1, 1], [1])

    As result we obtained quotient ``x + 1`` and remainder ``1``, thus::

       >>> gf_add_mul(ZZ.map([1]), ZZ.map([1, 1]), ZZ.map([1, 1, 0]), 2, ZZ)
       [1, 0, 1, 1]

    References
    ==========

    .. [1] [Monagan93]_
    .. [2] [Gathen99]_

    """
    if not g:
        raise ZeroDivisionError("polynomial division")

    df = len(f) - 1
    dg = len(g) - 1

    if df < dg:
        return [], f

    inv = K.invert(g[0], p)
    dq = df - dg
    h = f[:]

    # First the quotient, then the remainder. h[j] is a coefficient of the
    # quotient for j <= dq.
    for i in range(dq + 1):
        c = h[i]

        for j in range(i - dg if i > dg else 0, i):
            c -= h[j]*g[i - j]

        h[i] = c*inv % p

    for i in range(dq + 1, df + 1):
        c = h[i]

        for j in range(i - dg if i > dg else 0, dq + 1):
            c -= h[j]*g[i - j]

        h[i] = c % p

    return h[:dq + 1], gf_strip(h[dq + 1:])
