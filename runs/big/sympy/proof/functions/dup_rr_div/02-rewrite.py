def _dup_rr_div_step(r: dup[Eeuclid], g: dup[Eeuclid], c: Eeuclid, K: Domain[Eeuclid]) -> dup[Eeuclid]:
    """
    Subtract the multiple ``c`` of ``g`` from ``r``, aligned at the leading term.
    """
    return dup_strip([ a - b * c for a, b in zip(r, g) ] + r[len(g):], K)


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

    q: dup[Eeuclid] = []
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
            r = _dup_rr_div_step(r, g, c, K)

        _dr, dr = dr, len(r) - 1

        if dr < dg:
            break
        elif not (dr < _dr):
            raise PolynomialDivisionFailed(f, g, K)

    return q, r
