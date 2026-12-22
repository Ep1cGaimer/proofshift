def dup_diff(f: dup[Er], m: int, K: Domain[Er]) -> dup[Er]:
    """
    ``m``-th order derivative of a polynomial in ``K[x]``.

    Examples
    ========

    >>> from sympy.polys import ring, ZZ
    >>> R, x = ring("x", ZZ)

    >>> R.dup_diff(x**3 + 2*x**2 + 3*x + 4, 1)
    3*x**2 + 4*x + 3
    >>> R.dup_diff(x**3 + 2*x**2 + 3*x + 4, 2)
    6*x + 4

    """
    if m <= 0:
        return f

    n = len(f) - 1

    if n < m:
        return []

    if m == 1:
        h = [(n - i)*f[i] for i in range(n)]
    else:
        h = []

        for c in f[:-m]:
            k = n

            for i in range(n - 1, n - m, -1):
                k *= i

            h.append(k*c)
            n -= 1

    if h[0]:
        return h
    else:
        return dup_strip(h, K)
