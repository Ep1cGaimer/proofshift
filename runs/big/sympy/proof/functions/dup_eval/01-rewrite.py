def dup_eval(f: dup[Er], a: Er, K: Domain[Er]) -> Er:
    """
    Evaluate a polynomial at ``x = a`` in ``K[x]`` using Horner scheme.

    Examples
    ========

    >>> from sympy.polys import ring, ZZ
    >>> R, x = ring("x", ZZ)

    >>> R.dup_eval(x**2 + 2*x + 3, 2)
    11

    """
    if not a:
        return f[-1] if f else K.zero
    elif a == 1:
        return sum(f)

    result = K.zero

    for c in f:
        result = result*a + c

    return result
