def dup_mul_term(f: dup[Er], c: Er, i: int, K: Domain[Er]) -> dup[Er]:
    """
    Multiply ``f`` by ``c*x**i`` in ``K[x]``.

    Examples
    ========

    >>> from sympy.polys import ring, ZZ
    >>> R, x = ring("x", ZZ)

    >>> R.dup_mul_term(x**2 - 1, ZZ(3), 2)
    3*x**4 - 3*x**2

    """
    if not c or not f:
        return []
    elif c == 1:
        return f + [K.zero]*i
    elif not i:
        return [ a * c for a in f ]
    else:
        return [ a * c for a in f ] + [K.zero]*i
