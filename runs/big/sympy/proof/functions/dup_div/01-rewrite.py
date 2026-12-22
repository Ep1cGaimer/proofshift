def _dup_div_monic(f: dup[Er], g: dup[Er]) -> tuple[dup[Er], dup[Er]]:
    """
    Quotient and remainder of ``f`` by a monic ``g`` of degree at least 1.

    The degree of ``f`` is at least that of ``g``. The coefficients can be of any
    exact ring. The remainder can have leading zeros.
    """

    k = len(g) - 1
    n = len(f) - k
    q: list[Er] = []

    if k == 1:
        # Horner's scheme.
        b = g[1]
        c = f[0]

        for a in f[1:]:
            q.append(c)
            c = a - c*b

        return q, [c]

    # Three steps at a time: h has the coefficients that they change.
    g = g + [0, 0]
    e = k + 3
    h = f[:e]

    while n >= 3:
        a = h[0]
        b = h[1] - a*g[1]
        c = h[2] - a*g[2] - b*g[1]
        q += [a, b, c]
        h = [h[i] - a*g[i] - b*g[i - 1] - c*g[i - 2] for i in range(3, k + 3)]
        h += f[e:e + 3]
        e += 3
        n -= 3

    if n == 2:
        a = h[0]
        b = h[1] - a*g[1]
        q += [a, b]
        h = [h[i] - a*g[i] - b*g[i - 1] for i in range(2, k + 2)]
    elif n:
        a = h[0]
        q.append(a)
        h = [h[i] - a*g[i] for i in range(1, k + 1)]

    return q, h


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

    if K.is_ZZ:
        if f[0] % lc:
            return [], f
        if not f[0]:
            # The leading term does not go away.
            raise PolynomialDivisionFailed(f, g, K)

        n = df - dg + 1

        if lc == 1:
            if not dg:
                return f[:], []

            if n == 1:
                a = f[0]
                r = [f[i] - a*g[i] for i in range(1, n + dg)]
                return [a], r if r[0] else dup_strip(r, K)

            q, r = _dup_div_monic(f, g)
            return q, r if r[0] else dup_strip(r, K)

        q = [K.zero]*n
        r = f[:]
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

    if (K.is_QQ or K.is_Algebraic) and f[0]:
        # In an exact field the leading term always goes away.
        n = df - dg + 1
        q = [K.zero]*n
        r = f[:]
        t = g[1:]
        monic = lc == K.one

        for i in range(n):
            a = r[i]

            if a:
                q[i] = c = a if monic else K.exquo(a, lc)

                for b in t:
                    i += 1

                    if b:
                        r[i] -= b*c

        return q, dup_strip(r[n:], K)

    if K.is_Field:
        return dup_ff_div(f, g, K) # type: ignore
    else:
        return dup_rr_div(f, g, K) # type: ignore
