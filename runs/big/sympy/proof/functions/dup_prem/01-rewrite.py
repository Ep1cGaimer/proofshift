def dup_prem(f: dup[Er], g: dup[Er], K: Domain[Er]) -> dup[Er]:
    """
    Polynomial pseudo-remainder in ``K[x]``.

    Examples
    ========

    >>> from sympy.polys import ring, ZZ
    >>> R, x = ring("x", ZZ)

    >>> R.dup_prem(x**2 + 1, 2*x - 4)
    20

    """
    if not g:
        raise ZeroDivisionError("polynomial division")

    dg = len(g) - 1

    if len(f) <= dg:
        return f

    lc = g[0]

    if not lc or not f[0]:
        if lc or f[0]:
            # The leading term does not go away.
            raise PolynomialDivisionFailed(f, g, K)
        return []

    n = len(f) - dg

    if n == 2:
        # The usual case: two steps done at once.
        a = f[0]
        c = lc*f[1] - a*g[1] if dg else K.zero
        a *= lc
        b = lc*lc
        r = [b*f[j] - a*g[j] - c*g[j - 1] for j in range(2, dg + 1)]

        if dg:
            r.append(b*f[-1] - c*g[-1])
    else:
        # r holds the coefficients of the remainder under those of g. The rest of
        # f gets its power of lc only when it is needed.
        r = f[:dg + 1]
        b = K.one
        m = n

        for i in range(dg + 1, dg + n + 1):
            c = r[0]

            if c:
                r = [lc*r[j] - c*g[j] for j in range(1, dg + 1)]
                b *= lc
                m -= 1
            else:
                r = r[1:]

            if i < dg + n:
                r.append(b*f[i])

        if m and lc != 1:
            b = lc**m
            r = [a*b for a in r]

    return dup_strip(r, K)
