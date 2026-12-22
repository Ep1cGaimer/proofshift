def _dup_zz_hensel_add(r, f, g, K):
    """
    Add ``f*g`` to the list ``r`` in place, aligned at the constant term.
    """
    n, m = len(f), len(g)

    if n >= 12 and m >= 12:
        h = dup_mul(f, g, K)
        i = len(r) - len(h)

        for a in h:
            r[i] += a
            i += 1

        return

    if n > m:
        f, g = g, f

    i = len(r) - n - m + 1

    for a in f:
        if a:
            j = i
            for b in g:
                r[j] += a*b
                j += 1
        i += 1


def _dup_zz_hensel_div(f, h, m, K):
    """
    Divide the list ``f`` by a monic ``h`` modulo ``m``.

    The quotient has coefficients in ``[0, m)``. The remainder is not reduced
    and can have leading zeros, there are ``len(h) - 1`` of its coefficients if
    ``f`` has as many.
    """
    n = len(f) - len(h) + 1

    if n <= 0:
        return [], f

    k = len(h) - 1

    if n*k >= 200:
        q, r = gf_div([ a % m for a in f ], [ a % m for a in h ], m, K)
        return q, [K.zero]*(k - len(r)) + r

    r = f[:]
    t = h[1:]

    for i in range(n):
        r[i] = c = r[i] % m

        if c:
            for b in t:
                i += 1
                r[i] -= c*b

    return r[:n], r[n:]


def _dup_zz_hensel_step_small(m, f, g, h, s, t, K):
    """
    ``dup_zz_hensel_step`` with corrections that are computed modulo ``m``.

    The new polynomials are the old ones plus ``m`` times a correction, because
    ``f - g*h`` and ``s*g + t*h - 1`` are multiples of ``m``. Returns ``None``
    if the arguments do not have this form.
    """
    lg = len(g)
    lh = len(h)
    n = lg + lh - 1

    if m < 2 or len(f) != n or h[0] != 1:
        return None

    M = m**2
    half = M // 2

    # e = (f - g*h)/m
    r = [K.zero]*n
    _dup_zz_hensel_add(r, g, h, K)
    e = [ a - b for a, b in zip(f, r) ]

    for a in e:
        if a % m:
            return None

    if any(e):
        e = [ a // m % m for a in e ]

        # Divide s*e by h and correct h by the remainder.
        r = [K.zero]*(len(s) + n - 1)
        _dup_zz_hensel_add(r, s, e, K)
        q, r = _dup_zz_hensel_div(r, h, m, K)

        k = lh - len(r)
        H = h[:k] + [ (a + m*b) % M for a, b in zip(h[k:], r) ]

        # Correct g by t*e + q*g, which has no higher terms modulo m.
        r = [K.zero]*max(len(t) + n - 1, len(q) + n)
        _dup_zz_hensel_add(r, t, e, K)
        _dup_zz_hensel_add(r, q, g, K)
        k = len(r) - lg

        for a in r[:k]:
            if a % m:
                return None

        G = [ (a + m*b) % M for a, b in zip(g, r[k:]) ]
    else:
        G = [ a % M for a in g ]
        H = h

    G = [ a - M if a > half else a for a in G ]
    H = [ a - M if (a := b % M) > half else a for b in H ]

    # b = (s*G + t*H - 1)/m
    r = [K.zero]*max(len(s) + lg - 1, len(t) + lh - 1)
    _dup_zz_hensel_add(r, s, G, K)
    _dup_zz_hensel_add(r, t, H, K)
    r[-1] -= 1

    for a in r:
        if a % m:
            return None

    b = [ a // m % m for a in r ]
    n = len(b)

    # Divide s*b by h, which is H modulo m, and correct s by the remainder.
    r = [K.zero]*(len(s) + n - 1)
    _dup_zz_hensel_add(r, s, b, K)
    c, d = _dup_zz_hensel_div(r, h, m, K)

    k = len(d) - len(s)

    if k < 0:
        return None

    S = [ -m*a % M for a in d[:k] ]
    S += [ (a - m*b) % M for a, b in zip(s, d[k:]) ]

    # Correct t by t*b + c*g, which has no higher terms modulo m.
    r = [K.zero]*max(len(t) + n - 1, len(c) + lg - 1)
    _dup_zz_hensel_add(r, t, b, K)
    _dup_zz_hensel_add(r, c, g, K)
    k = len(r) - len(t)

    for a in r[:k]:
        if a % m:
            return None

    T = [ (a - m*b) % M for a, b in zip(t, r[k:]) ]

    S = [ a - M if a > half else a for a in S ]
    T = [ a - M if a > half else a for a in T ]

    return dup_strip(G, K), H, dup_strip(S, K), dup_strip(T, K)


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
    if g and h and s and t:
        # The usual case.
        r = _dup_zz_hensel_step_small(m, f, g, h, s, t, K)

        if r is not None:
            return r

    M = m**2

    e = dup_sub_mul(f, g, h, K)
    e = dup_trunc(e, M, K)

    q, r = dup_div(dup_mul(s, e, K), h, K)

    q = dup_trunc(q, M, K)
    r = dup_trunc(r, M, K)

    u = dup_add(dup_mul(t, e, K), dup_mul(q, g, K), K)
    G = dup_trunc(dup_add(g, u, K), M, K)
    H = dup_trunc(dup_add(h, r, K), M, K)

    u = dup_add(dup_mul(s, G, K), dup_mul(t, H, K), K)
    b = dup_trunc(dup_sub(u, [K.one], K), M, K)

    c, d = dup_div(dup_mul(s, b, K), H, K)

    c = dup_trunc(c, M, K)
    d = dup_trunc(d, M, K)

    u = dup_add(dup_mul(t, b, K), dup_mul(c, G, K), K)
    S = dup_trunc(dup_sub(s, d, K), M, K)
    T = dup_trunc(dup_sub(t, u, K), M, K)

    return G, H, S, T
