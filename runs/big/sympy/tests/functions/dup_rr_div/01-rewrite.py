def dup_rr_div(
    f: dup[Eeuclid], g: dup[Eeuclid], K: Domain[Eeuclid]
) -> tuple[dup[Eeuclid], dup[Eeuclid]]:
    """
    Univariate division with remainder over a ring.

    Examples
    ========

    >>> from sympy.polys import ring, ZZ
    >>> R, x = ring("x", ZZ)

    >>> R.dup_rr_div(x**2 + 1, 2*x - 4)
    (0, x**2 + 1)

    """
    df = len(f) - 1
    dg = len(g) - 1

    if not g:
        raise ZeroDivisionError("polynomial division")
    elif df < dg:
        return [], f

    lc_g = g[0]

    if f[0] % lc_g:
        return [], f
    if not f[0]:
        # The leading term does not go away.
        raise PolynomialDivisionFailed(f, g, K)

    n = df - dg + 1
    q = [K.zero]*n
    r = f[:]
    t = g[1:]

    for i in range(n):
        lc_r = r[i]

        if lc_r:
            if lc_r % lc_g:
                return q, r[i:]

            q[i] = c = lc_r // lc_g

            for b in t:
                i += 1
                r[i] -= c*b

    return q, dup_strip(r[n:], K)
