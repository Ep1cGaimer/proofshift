def dup_reverse(f: dup[Er], K: Domain[Er]) -> dup[Er]:
    """
    Compute ``x**n * f(1/x)``, i.e.: reverse ``f`` in ``K[x]``.

    Examples
    ========

    >>> from sympy.polys.domains import ZZ
    >>> from sympy.polys.densebasic import dup_reverse

    >>> f = ZZ.map([1, 2, 3, 0])

    >>> dup_reverse(f, ZZ)
    [3, 2, 1]

    """
    h = f[::-1]

    if not h or h[0]:
        return h
    else:
        return dup_strip(h, K)
