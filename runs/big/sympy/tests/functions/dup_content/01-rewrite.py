def dup_content(f: dup[Er], K: Domain[Er]) -> Er:
    """
    Compute the GCD of coefficients of ``f`` in ``K[x]``.

    Examples
    ========

    >>> from sympy.polys import ring, ZZ, QQ

    >>> R, x = ring("x", ZZ)
    >>> f = 6*x**2 + 8*x + 12

    >>> R.dup_content(f)
    2

    >>> R, x = ring("x", QQ)
    >>> f = 6*x**2 + 8*x + 12

    >>> R.dup_content(f)
    2

    """
    cont = K.zero
    gcd = K.gcd

    for c in f:
        cont = gcd(cont, c)

        if cont == 1:
            break

    return cont
