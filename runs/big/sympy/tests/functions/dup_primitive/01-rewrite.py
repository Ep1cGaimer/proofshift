def dup_primitive(f: dup[Er], K: Domain[Er]) -> tuple[Er, dup[Er]]:
    """
    Compute content and the primitive form of ``f`` in ``K[x]``.

    Examples
    ========

    >>> from sympy.polys import ring, ZZ, QQ

    >>> R, x = ring("x", ZZ)
    >>> f = 6*x**2 + 8*x + 12

    >>> R.dup_primitive(f)
    (2, 3*x**2 + 4*x + 6)

    >>> R, x = ring("x", QQ)
    >>> f = 6*x**2 + 8*x + 12

    >>> R.dup_primitive(f)
    (2, 3*x**2 + 4*x + 6)

    """
    if not f:
        return K.zero, f

    cont = K.zero
    gcd = K.gcd

    for c in f:
        cont = gcd(cont, c)

        if cont == 1:
            return cont, f

    if not cont:
        raise ZeroDivisionError('polynomial division')

    return cont, [c // cont for c in f]
