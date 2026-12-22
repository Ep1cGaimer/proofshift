def dup_shift(f: dup[Er], a: Er, K: Domain[Er]) -> dup[Er]:
    """
    Evaluate efficiently Taylor shift ``f(x + a)`` in ``K[x]``.

    Examples
    ========

    >>> from sympy.polys import ring, ZZ
    >>> R, x = ring("x", ZZ)

    >>> R.dup_shift(x**2 - 2*x + 1, ZZ(2))
    x**2 + 2*x + 1

    """
    r = list(f)
    n = len(r)

    # Two passes of Horner's scheme at once: c is the last value of the first
    # one and d is the last value of the second one.
    for i in range(n, 2, -2):
        c = r[0]
        d = c

        for j in range(1, i - 1):
            c = r[j] + a*c
            d = c + a*d
            r[j] = d

        r[i - 1] += a*c

    if n > 1 and n % 2 == 0:
        r[1] += a*r[0]

    return r
