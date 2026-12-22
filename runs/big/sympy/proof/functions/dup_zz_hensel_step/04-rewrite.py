def _dup_div_add_term(f, c, i, K):
    """
    Add ``c*x**i`` to ``f`` in ``K[x]``.
    """
    if not c:
        return f

    n = len(f)
    m = n - i - 1

    if i == n - 1:
        return dup_strip([f[0] + c] + f[1:], K)
    else:
        if i >= n:
            return [c] + [K.zero]*(i - n) + f
        else:
            return f[:m] + [f[m] + c] + f[m + 1:]


def _dup_div_step(r, g, c, K):
    """
    Subtract the multiple ``c`` of ``g`` from ``r``, aligned at the leading term.
    """
    return dup_strip([ a - b * c for a, b in zip(r, g) ] + r[len(g):], K)


def _dup_div_ring(f, g, K):
    """
    Univariate division with remainder over a ring.
    """
    df = len(f) - 1
    dg = len(g) - 1

    q: list[int] = []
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

        q = _dup_div_add_term(q, c, dr - dg, K)

        if c:
            r = _dup_div_step(r, g, c, K)

        _dr, dr = dr, len(r) - 1

        if dr < dg:
            break
        elif not (dr < _dr):
            # Not possible with exact division: raises the error.
            return dup_div(f, g, K)

    return q, r


def dup_zz_hensel_step(m, f, g, h, s, t, K):
    """
    One step in Hensel lifting in `Z[x]`.

    Given positive integer `m` and `Z[x]` polynomials `f`, `g`, `h`, `s`
    and `t` such that::

        f = g*h (mod m)
        s*g + t*h = 1 (mod m)

        lc(f) is not a zero divisor (mod m)
        lc(h) = 1

        deg(f) = deg(g) + deg(h)
        deg(s) < deg(h)
        deg(t) < deg(g)

    returns polynomials `G`, `H`, `S` and `T`, such that::

        f = G*H (mod m**2)
        S*G + T*H = 1 (mod m**2)

    References
    ==========

    .. [1] [Gathen99]_

    """
    M = m**2

    e = dup_sub_mul(f, g, h, K)
    e = dup_trunc(e, M, K)

    q, r = _dup_div_ring(dup_mul(s, e, K), h, K)

    q = dup_trunc(q, M, K)
    r = dup_trunc(r, M, K)

    u = dup_add(dup_mul(t, e, K), dup_mul(q, g, K), K)
    G = dup_trunc(dup_add(g, u, K), M, K)
    H = dup_trunc(dup_add(h, r, K), M, K)

    u = dup_add(dup_mul(s, G, K), dup_mul(t, H, K), K)
    b = dup_trunc(dup_sub(u, [K.one], K), M, K)

    c, d = _dup_div_ring(dup_mul(s, b, K), H, K)

    c = dup_trunc(c, M, K)
    d = dup_trunc(d, M, K)

    u = dup_add(dup_mul(t, b, K), dup_mul(c, G, K), K)
    S = dup_trunc(dup_sub(s, d, K), M, K)
    T = dup_trunc(dup_sub(t, u, K), M, K)

    return G, H, S, T
