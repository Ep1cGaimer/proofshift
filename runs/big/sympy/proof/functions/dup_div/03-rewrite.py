def _dup_div_step(r: dup[Er], g: dup[Er], c: Er, K: Domain[Er]) -> dup[Er]:
    """
    Subtract the multiple ``c`` of ``g`` from ``r``, aligned at the leading term.
    """
    return dup_strip([ a - b * c for a, b in zip(r, g) ] + r[len(g):], K)


def _dup_div_ring(f: dup[Er], g: dup[Er], K: Domain[Er]) -> tuple[dup[Er], dup[Er]]:
    """
    Univariate division with remainder over a ring.
    """
    df = len(f) - 1
    dg = len(g) - 1

    q: dup[Er] = []
    r = f
    dr = df

    if not g:
        raise ZeroDivisionError("polynomial division")
    elif df < dg:
        return q, r

    lc_g = g[0]

    while True:
        lc_r = r[0]

        if lc_r % lc_g:
            break

        c = K.exquo(lc_r, lc_g)

        q = dup_add_term(q, c, dr - dg, K)

        if c:
            r = _dup_div_step(r, g, c, K)

        _dr, dr = dr, len(r) - 1

        if dr < dg:
            break
        elif not (dr < _dr):
            raise PolynomialDivisionFailed(f, g, K)

    return q, r


def dup_div(f: dup[Er], g: dup[Er], K: Domain[Er]) -> tuple[dup[Er], dup[Er]]:
    """
    Polynomial division with remainder in ``K[x]``.

    Examples
    ========

    >>> from sympy.polys import ring, ZZ, QQ

    >>> R, x = ring("x", ZZ)
    >>> R.dup_div(x**2 + 1, 2*x - 4)
    (0, x**2 + 1)

    >>> R, x = ring("x", QQ)
    >>> R.dup_div(x**2 + 1, 2*x - 4)
    (1/2*x + 1, 5)

    """
    if K.is_Field:
        return dup_ff_div(f, g, K) # type: ignore
    else:
        return _dup_div_ring(f, g, K)
