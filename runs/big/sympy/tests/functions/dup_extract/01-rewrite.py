def dup_extract(f: dup[Er], g: dup[Er], K: Domain[Er]) -> tuple[Er, dup[Er], dup[Er]]:
    """
    Extract common content from a pair of polynomials in ``K[x]``.

    Examples
    ========

    >>> from sympy.polys import ring, ZZ
    >>> R, x = ring("x", ZZ)

    >>> R.dup_extract(6*x**2 + 12*x + 18, 4*x**2 + 8*x + 12)
    (2, 3*x**2 + 6*x + 9, 2*x**2 + 4*x + 6)

    """
    cont = K.zero
    gcd = K.gcd

    for c in f:
        cont = gcd(cont, c)

        if cont == 1:
            return cont, f, g

    for c in g:
        cont = gcd(cont, c)

        if cont == 1:
            return cont, f, g

    if cont:
        if f:
            f = [c // cont for c in f]
        if g:
            g = [c // cont for c in g]

    return cont, f, g
