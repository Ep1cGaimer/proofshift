def dup_terms_gcd(f: dup[Er], K: Domain[Er]) -> tuple[int, dup[Er]]:
    """
    Remove GCD of terms from ``f`` in ``K[x]``.

    Examples
    ========

    >>> from sympy.polys.domains import ZZ
    >>> from sympy.polys.densebasic import dup_terms_gcd

    >>> f = ZZ.map([1, 0, 1, 0, 0])

    >>> dup_terms_gcd(f, ZZ)
    (2, [1, 0, 1])

    """
    if not f or f[-1]:
        return 0, f

    n = len(f) - 1

    if not f[0] and not any(f):
        return n + 1, []

    # There is a nonzero coefficient, so the loop stops.
    i = n - 1

    while not f[i]:
        i -= 1

    return n - i, f[:i + 1]
