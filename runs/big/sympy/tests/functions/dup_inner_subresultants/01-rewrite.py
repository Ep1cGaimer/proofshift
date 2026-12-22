def _dup_subresultants_prem(f: dup[Er], g: dup[Er], K: Domain[Er]) -> dup[Er]:
    """
    Pseudo-remainder of ``f`` by ``g``, of degree not above that of ``f``.
    """
    dg = len(g) - 1
    lc = g[0]

    if not lc or not f[0]:
        return dup_prem(f, g, K)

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


def dup_inner_subresultants(f: dup[Er], g: dup[Er], K: Domain[Er]):
    """
    Subresultant PRS algorithm in `K[x]`.

    Computes the subresultant polynomial remainder sequence (PRS)
    and the non-zero scalar subresultants of `f` and `g`.
    By [1] Thm. 3, these are the constants '-c' (- to optimize
    computation of sign).
    The first subdeterminant is set to 1 by convention to match
    the polynomial and the scalar subdeterminants.
    If 'deg(f) < deg(g)', the subresultants of '(g,f)' are computed.

    Examples
    ========

    >>> from sympy.polys import ring, ZZ
    >>> R, x = ring("x", ZZ)

    >>> R.dup_inner_subresultants(x**2 + 1, x**2 - 1)
    ([x**2 + 1, x**2 - 1, -2], [1, 1, 4])

    References
    ==========

    .. [1] W.S. Brown, The Subresultant PRS Algorithm.
           ACM Transaction of Mathematical Software 4 (1978) 237-249

    """
    n = len(f) - 1
    m = len(g) - 1

    if n < m:
        f, g = g, f
        n, m = m, n

    if not f:
        return [], []

    if not g:
        return [f], [K.one]

    R = [f, g]
    d = n - m

    h = _dup_subresultants_prem(f, g, K)

    if not d % 2:
        h = [-a for a in h]

    lc = g[0]
    c = lc**d

    # Conventional first scalar subdeterminant is 1
    S = [K.one, c]
    c = -c

    while h:
        k = len(h) - 1
        R.append(h)

        f, g, m, d = g, h, k, m - k

        b = -lc * c**d

        h = _dup_subresultants_prem(f, g, K)

        if h:
            h = dup_exquo_ground(h, b, K)

        lc = g[0]

        if d > 1:        # abnormal case
            q = c**(d - 1)
            c = (-lc)**d // q
        else:
            c = -lc

        S.append(-c)

    return R, S
