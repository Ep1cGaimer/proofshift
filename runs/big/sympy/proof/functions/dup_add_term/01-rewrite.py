def dup_add_term(f: dup[Er], c: Er, i: int, K: Domain[Er]) -> dup[Er]:
    """
    Add ``c*x**i`` to ``f`` in ``K[x]``.

    Examples
    ========

    >>> from sympy.polys import ring, ZZ
    >>> R, x = ring("x", ZZ)

    >>> R.dup_add_term(x**2 - 1, ZZ(2), 4)
    2*x**4 + x**2 - 1

    """
    if not c:
        return f

    n = len(f)

    if i >= n:
        return [c] + [K.zero]*(i - n) + f

    h = f[:]
    h[n - i - 1] += c

    if i == n - 1:
        return dup_strip(h, K)
    else:
        return h
