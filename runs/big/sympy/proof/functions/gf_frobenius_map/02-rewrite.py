def gf_frobenius_map(
    f: dup[MPZ], g: dup[MPZ], b: list[dup[MPZ]], p: MPZ, K: Domain[MPZ]
) -> dup[MPZ]:
    """
    compute gf_pow_mod(f, p, g, p, K) using the Frobenius map

    Parameters
    ==========

    f, g : polynomials in ``GF(p)[x]``
    b : frobenius monomial base
    p : prime number
    K : domain

    Examples
    ========

    >>> from sympy.polys.domains import ZZ
    >>> from sympy.polys.galoistools import gf_frobenius_monomial_base, gf_frobenius_map
    >>> f = ZZ.map([2, 1, 0, 1])
    >>> g = ZZ.map([1, 0, 2, 1])
    >>> p = 5
    >>> b = gf_frobenius_monomial_base(g, p, ZZ)
    >>> r = gf_frobenius_map(f, g, b, p, ZZ)
    >>> gf_frobenius_map(f, g, b, p, ZZ)
    [4, 0, 3]
    """
    if len(f) >= len(g):
        f = gf_rem(f, g, p, K)
    if not f:
        return []
    n = len(f) - 1
    sf = [f[-1]]
    for i in range(1, n + 1):
        r = b[i]
        c = f[n - i]
        if c:
            if len(sf) == len(r):
                sf = gf_strip([(a + c * x) % p for a, x in zip(sf, r)])
            else:
                sf = gf_add(sf, gf_mul_ground(r, c, p, K), p, K)
    return sf
