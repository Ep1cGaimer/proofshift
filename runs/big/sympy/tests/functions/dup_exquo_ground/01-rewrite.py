def dup_exquo_ground(f: dup[Er], c: Er, K: Domain[Er]) -> dup[Er]:
    """
    Exact quotient by a constant in ``K[x]``.

    Examples
    ========

    >>> from sympy.polys import ring, QQ
    >>> R, x = ring("x", QQ)

    >>> R.dup_exquo_ground(x**2 + 2, QQ(2))
    1/2*x**2 + 1

    """
    if not c:
        raise ZeroDivisionError('polynomial division')
    if not f:
        return f

    q = [ a // c for a in f ]

    # The remainders have the same sign: they are all zero if their sum is.
    if sum(f) != c*sum(q):
        # Raises the error for the first one that is not divisible.
        return [ K.exquo(a, c) for a in f ]

    return q
