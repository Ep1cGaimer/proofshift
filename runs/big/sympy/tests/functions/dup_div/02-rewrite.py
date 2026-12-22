def _dup_div_monic(
    f: dup[Er], g: dup[Er], K: Domain[Er]
) -> tuple[dup[Er], dup[Er]]:
    """
    Quotient and remainder of ``f`` by a monic ``g`` of positive degree.

    The degree of ``f`` is at least that of ``g``.
    """
    dg = len(g) - 1
    n = len(f) - dg
    q: list[Er] = []

    if n > 2:
        # Three steps at a time: h has the coefficients that they change.
        g = g + [K.zero, K.zero]
        k = dg + 3
        h = f[:k]

        while n > 2:
            a = h[0]
            b = h[1] - a*g[1]
            c = h[2] - a*g[2] - b*g[1]
            q += [a, b, c]
            h = [
                h[i] - a*g[i] - b*g[i - 1] - c*g[i - 2]
                for i in range(3, dg + 3)
            ]
            h += f[k:k + 3]
            k += 3
            n -= 3

        f = h

    if n:
        a = f[0]
        q.append(a)

        if n == 1:
            f = [f[i] - a*g[i] for i in range(1, dg + 1)]
        else:
            b = f[1] - a*g[1]
            q.append(b)
            h = [f[i] - a*g[i] - b*g[i - 1] for i in range(2, dg + 1)]
            h.append(f[dg + 1] - b*g[dg])
            f = h

    return q, f if f[0] else dup_strip(f, K)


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
    df = len(f) - 1
    dg = len(g) - 1

    if not g:
        raise ZeroDivisionError("polynomial division")
    elif df < dg:
        return [], f

    lc = g[0]
    a = f[0]

    if a % lc:
        return [], f
    if not a:
        # The leading term does not go away.
        raise PolynomialDivisionFailed(f, g, K)

    if lc == 1:
        if not dg:
            return f[:], []

        if df == dg:
            r = [f[i] - a*g[i] for i in range(1, df + 1)]
            return [a], r if r[0] else dup_strip(r, K)

        if df == dg + 1:
            b = f[1] - a*g[1]
            r = [f[i] - a*g[i] - b*g[i - 1] for i in range(2, df)]
            r.append(f[df] - b*g[dg])
            return [a, b], r if r[0] else dup_strip(r, K)

        n = df - dg + 1

        if n*dg >= 160 and 2*g.count(K.zero) <= dg:
            return _dup_div_monic(f, g, K)

        # In the end r has the quotient, followed by the remainder.
        r = f[:]
        t = g[1:]

        for i in range(n):
            a = r[i]

            if a:
                for b in t:
                    i += 1
                    r[i] -= a*b

        q = r[:n]
        r = r[n:]

        return q, r if r[0] else dup_strip(r, K)

    n = df - dg + 1

    if n == 1:
        c = a // lc
        r = [f[i] - c*g[i] for i in range(1, dg + 1)]
        return [c], dup_strip(r, K)

    q = [K.zero]*n
    r = f[:]

    if 2*g.count(K.zero) > dg:
        # The other coefficients of g with their offsets, without the zeros.
        s = [(j, g[j]) for j in range(1, dg + 1) if g[j]]

        for i in range(n):
            a = r[i]

            if a:
                if a % lc:
                    return q, r[i:]

                q[i] = c = a // lc

                for j, b in s:
                    r[i + j] -= c*b
    else:
        t = g[1:]

        for i in range(n):
            a = r[i]

            if a:
                if a % lc:
                    return q, r[i:]

                q[i] = c = a // lc

                for b in t:
                    i += 1
                    r[i] -= c*b

    return q, dup_strip(r[n:], K)
