def dup_inflate(f: dup[Er], m: int, K: Domain[Er]) -> dup[Er]:
    """
    Map ``y`` to ``x**m`` in a polynomial in ``K[x]``.

    Examples
    ========

    >>> from sympy.polys.domains import ZZ
    >>> from sympy.polys.densebasic import dup_inflate

    >>> f = ZZ.map([1, 1, 1])

    >>> dup_inflate(f, 3, ZZ)
    [1, 0, 0, 1, 0, 0, 1]

    """
    if m <= 0:
        raise IndexError("'m' must be positive, got %s" % m)
    if m == 1 or not f:
        return f

    result = [f[0]]
    zeros = [K.zero] * (m - 1)

    for coeff in f[1:]:
        result.extend(zeros)
        result.append(coeff)

    return result
