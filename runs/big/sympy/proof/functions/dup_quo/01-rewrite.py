def dup_quo(f: dup[Er], g: dup[Er], K: Domain[Er]) -> dup[Er]:
    """
    Returns polynomial quotient in ``K[x]``.

    Examples
    ========

    >>> from sympy.polys import ring, ZZ, QQ

    >>> R, x = ring("x", ZZ)
    >>> R.dup_quo(x**2 + 1, 2*x - 4)
    0

    >>> R, x = ring("x", QQ)
    >>> R.dup_quo(x**2 + 1, 2*x - 4)
    1/2*x + 1

    """
    df = len(f) - 1
    dg = len(g) - 1

    if not g:
        raise ZeroDivisionError("polynomial division")
    elif df < dg:
        return []

    lc = g[0]
    a = f[0]

    if a % lc:
        return []
    if not a:
        # The leading term does not go away.
        raise PolynomialDivisionFailed(f, g, K)

    # Only the first n coefficients of f and of g matter.
    n = df - dg + 1

    if lc == 1:
        if not dg:
            return f[:]
        elif n == 1:
            return [a]
        elif n == 2:
            return [a, f[1] - a*g[1]]
        elif n == 3:
            b = f[1] - a*g[1]

            if dg == 1:
                return [a, b, f[2] - b*g[1]]
            else:
                return [a, b, f[2] - a*g[2] - b*g[1]]

        if dg <= 3:
            # Every coefficient of the quotient from the ones before it.
            q = []
            u = v = w = K.zero

            if dg == 1:
                b = g[1]

                for a in f[:n]:
                    u = a - u*b
                    q.append(u)
            elif dg == 2:
                _, b, c = g

                if b:
                    for a in f[:n]:
                        u, v = a - u*b - v*c, u
                        q.append(u)
                else:
                    for a in f[:n]:
                        u, v = a - v*c, u
                        q.append(u)
            else:
                _, b, c, d = g

                for a in f[:n]:
                    u, v, w = a - u*b - v*c - w*d, u, v
                    q.append(u)

            return q

        h = f[:n]
        t = g[1:n]

        if 2*t.count(K.zero) > len(t):
            # The other coefficients of g with their offsets, without the zeros.
            s = [(j, b) for j, b in enumerate(t, 1) if b]

            for i in range(n):
                a = h[i]

                if a:
                    m = n - 1 - i

                    for j, b in s:
                        if j > m:
                            break

                        h[i + j] -= a*b
        else:
            for i in range(n):
                a = h[i]

                if a:
                    for b in t[:n - 1 - i]:
                        i += 1
                        h[i] -= a*b

        return h

    if n == 1:
        return [a // lc]

    q = [K.zero]*n
    h = f[:n]
    t = g[1:n]

    if 2*t.count(K.zero) > len(t):
        s = [(j, b) for j, b in enumerate(t, 1) if b]

        for i in range(n):
            a = h[i]

            if a:
                if a % lc:
                    return q

                q[i] = c = a // lc
                m = n - 1 - i

                for j, b in s:
                    if j > m:
                        break

                    h[i + j] -= c*b

        return q

    for i in range(n):
        a = h[i]

        if a:
            if a % lc:
                return q

            q[i] = c = a // lc

            for b in t[:n - 1 - i]:
                i += 1
                h[i] -= c*b

    return q
