def _gf_add_mul_ground(f: dup[MPZ], g: dup[MPZ], a: MPZ, p: MPZ, K: Domain[MPZ]) -> dup[MPZ]:
    """
    Compute ``f + a*g`` in ``GF(p)[x]``.
    """
    if a and len(f) == len(g):
        return gf_strip([(b + a * c) % p for b, c in zip(f, g)])
    else:
        return gf_add(f, gf_mul_ground(g, a, p, K), p, K)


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
        sf = _gf_add_mul_ground(sf, b[i], f[n - i], p, K)
    return sf
