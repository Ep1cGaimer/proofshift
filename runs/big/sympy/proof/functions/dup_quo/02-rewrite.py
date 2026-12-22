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
    if K.is_Field:
        return dup_div(f, g, K)[0]

    if not g:
        raise ZeroDivisionError("polynomial division")

    # The number of coefficients of the quotient. Only as many of those of f
    # and g matter.
    n = len(f) - len(g) + 1

    if n < 1:
        return []

    k = len(g)
    lc = g[0]
    h = f[:n]
    q: dup[Er] = []

    for i in range(n):
        # h has the coefficients that are left, under the last n - i of q.
        a = h[0]

        if a or not i:
            if a % lc:
                if i:
                    return q + [K.zero]*(n - i)
                else:
                    return []

            c = K.exquo(a, lc)

            if not a or c*lc != a:
                # The leading term does not go away.
                raise PolynomialDivisionFailed(f, g, K)

            m = min(k, n - i)
            h = [h[j] - c*g[j] for j in range(1, m)] + h[m:]
            q.append(c)
        else:
            h = h[1:]
            q.append(K.zero)

    return q
