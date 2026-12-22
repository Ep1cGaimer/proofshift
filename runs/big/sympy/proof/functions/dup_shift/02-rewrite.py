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
    f = list(f)
    n = len(f)

    # Two passes of Horner's scheme at once: c is the last value of the first
    # one and d is the last value of the second one.
    for i in range(n, 2, -2):
        c = f[0]
        d = c

        for j in range(1, i - 1):
            c = f[j] + a*c
            d = c + a*d
            f[j] = d

        f[i - 1] += a*c

    if n > 1 and n % 2 == 0:
        f[1] += a*f[0]

    return f
