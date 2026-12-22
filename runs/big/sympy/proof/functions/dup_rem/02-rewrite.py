def _dup_rem_monic(f: dup[Er], g: dup[Er], K: Domain[Er]) -> dup[Er]:
    """
    Remainder of ``f`` by a monic ``g`` of positive degree, three steps at a
    time. The degree of ``f`` is at least that of ``g`` plus 2.
    """
    dg = len(g) - 1
    n = len(f) - dg

    # h has the coefficients that the next steps change.
    g = g + [K.zero, K.zero]
    k = dg + 3
    h = f[:k]

    while n > 2:
        a = h[0]
        b = h[1] - a*g[1]
        c = h[2] - a*g[2] - b*g[1]
        h = [
            h[i] - a*g[i] - b*g[i - 1] - c*g[i - 2]
            for i in range(3, dg + 3)
        ]
        h += f[k:k + 3]
        k += 3
        n -= 3

    if n:
        a = h[0]

        if n == 1:
            h = [h[i] - a*g[i] for i in range(1, dg + 1)]
        else:
            b = h[1] - a*g[1]
            h = [h[i] - a*g[i] - b*g[i - 1] for i in range(2, dg + 2)]

    return h if h[0] else dup_strip(h, K)


def dup_rem(f: dup[Er], g: dup[Er], K: Domain[Er]) -> dup[Er]:
    """
    Returns polynomial remainder in ``K[x]``.

    Examples
    ========

    >>> from sympy.polys import ring, ZZ, QQ

    >>> R, x = ring("x", ZZ)
    >>> R.dup_rem(x**2 + 1, 2*x - 4)
    x**2 + 1

    >>> R, x = ring("x", QQ)
    >>> R.dup_rem(x**2 + 1, 2*x - 4)
    5

    """
    df = len(f) - 1
    dg = len(g) - 1

    if not g:
        raise ZeroDivisionError("polynomial division")
    elif df < dg:
        return f

    lc = g[0]
    a = f[0]

    if a % lc:
        return f
    if not a:
        # The leading term does not go away.
        raise PolynomialDivisionFailed(f, g, K)

    n = df - dg + 1

    if lc == 1:
        if not dg:
            return []

        if n == 1:
            r = [f[i] - a*g[i] for i in range(1, dg + 1)]
            return r if r[0] else dup_strip(r, K)

        if n == 2:
            b = f[1] - a*g[1]
            r = [f[i] - a*g[i] - b*g[i - 1] for i in range(2, df)]
            r.append(f[df] - b*g[dg])
            return r if r[0] else dup_strip(r, K)

        if dg <= 3:
            # Synthetic division: u and v are the coefficients that the next
            # step changes.
            if dg == 1:
                b = -g[1]
                u = K.zero

                for a in f:
                    u = u*b + a

                return [u] if u else []

            if dg == 2:
                _, b, c = g
                u = a
                v = f[1]

                for a in f[2:]:
                    u, v = v - u*b, a - u*c

                return [u, v] if u else dup_strip([u, v], K)

            _, b, c, d = g
            u = a
            v = f[1]
            w = f[2]

            for a in f[3:]:
                u, v, w = v - u*b, w - u*c, a - u*d

            return [u, v, w] if u else dup_strip([u, v, w], K)

        if n*dg >= 160 and 2*g.count(K.zero) <= dg:
            return _dup_rem_monic(f, g, K)

        r = f[:]
        t = g[1:]

        for i in range(n):
            a = r[i]

            if a:
                for b in t:
                    i += 1
                    r[i] -= a*b

        r = r[n:]
        return r if r[0] else dup_strip(r, K)

    if n == 1:
        c = a // lc
        r = [f[i] - c*g[i] for i in range(1, dg + 1)]
        return dup_strip(r, K)

    r = f[:]
    t = [(j, g[j]) for j in range(1, dg + 1) if g[j]]

    for i in range(n):
        a = r[i]

        if a:
            c, a = divmod(a, lc)

            if a:
                return r[i:]

            for j, b in t:
                r[i + j] -= c*b

    return dup_strip(r[n:], K)
