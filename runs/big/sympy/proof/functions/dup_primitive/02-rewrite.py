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

    if K.is_ZZ:
        cont = K.zero

        for c in f:
            cont = K.gcd(cont, c)

            if cont == 1:
                break

        if cont == 1:
            return cont, f

        return cont, dup_exquo_ground(f, cont, K)

    cont = dup_content(f, K)

    if K.is_one(cont):
        return cont, f
    else:
        return cont, dup_exquo_ground(f, cont, K)
