def dup_monic(f: dup[Ef], K: Field[Ef]) -> dup[Ef]:
    """
    Divide all coefficients by ``LC(f)`` in ``K[x]``.

    Examples
    ========

    >>> from sympy.polys import ring, ZZ, QQ

    >>> R, x = ring("x", ZZ)
    >>> R.dup_monic(3*x**2 + 6*x + 9)
    x**2 + 2*x + 3

    >>> R, x = ring("x", QQ)
    >>> R.dup_monic(3*x**2 + 4*x + 2)
    x**2 + 4/3*x + 2/3

    """
    if not f:
        return f

    lc = f[0]

    if lc == 1:
        return f

    if not lc:
        raise ZeroDivisionError('polynomial division')

    return [ K.exquo(cf, lc) for cf in f ]
