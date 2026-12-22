def _dup_content_ints(f: dup[Er], K: Domain[Er]) -> Er:
    """
    The content of a polynomial over the integers.
    """
    cont = K.zero

    for c in f:
        cont = K.gcd(cont, c)

        if cont == 1:
            break

    return cont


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
    if K.is_ZZ:
        fc = _dup_content_ints(f, K)
        gc = _dup_content_ints(g, K)
    else:
        fc = dup_content(f, K)
        gc = dup_content(g, K)

    gcd = K.gcd(fc, gc)

    if K.is_zero(gcd) or K.is_one(gcd):
        return gcd, f, g

    return gcd, dup_exquo_ground(f, gcd, K), dup_exquo_ground(g, gcd, K)
