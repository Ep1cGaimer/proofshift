def _gf_mul_packed(f: dup[MPZ], g: dup[MPZ], p: MPZ) -> dup[MPZ]:
    """
    Multiply nonempty polynomials in ``GF(p)[x]`` with nonnegative coefficients.

    Kronecker substitution: every coefficient gets a field of ``w`` bytes in one
    big integer, wide enough for any coefficient of the product, so that a
    single integer multiplication does all the work. The result can have
    leading zeros.
    """
    n, m = len(f), len(g)
    w = (min(n, m)*(max(f) or 1)*(max(g) or 1)).bit_length()//8 + 1

    a = int.from_bytes(b''.join([c.to_bytes(w, 'big') for c in f]), 'big')
    b = int.from_bytes(b''.join([c.to_bytes(w, 'big') for c in g]), 'big')

    size = (n + m - 1)*w
    h = (a*b).to_bytes(size, 'big')

    return [int.from_bytes(h[i:i + w], 'big') % p for i in range(0, size, w)]


def gf_mul(f: dup[MPZ], g: dup[MPZ], p: MPZ, K: Domain[MPZ]) -> dup[MPZ]:
    """
    Multiply polynomials in ``GF(p)[x]``.

    Examples
    ========

    >>> from sympy.polys.domains import ZZ
    >>> from sympy.polys.galoistools import gf_mul

    >>> gf_mul([3, 2, 4], [2, 2, 2], 5, ZZ)
    [1, 0, 3, 2, 3]

    """
    if not f or not g:
        return []

    if len(f) < len(g):
        f, g = g, f

    n, m = len(f), len(g)

    # Packing pays off unless the coefficients are large.
    if m >= 10 and min(f) >= 0 and min(g) >= 0 and p.bit_length() <= 4*m:
        if max(f) < p and max(g) < p:
            return gf_strip(_gf_mul_packed(f, g, p))

    h = [K.zero]*(n + m - 1)
    i = 0

    for b in g:
        if b:
            j = i
            for a in f:
                h[j] += a*b
                j += 1
        i += 1

    r = [a % p for a in h]

    if r[0]:
        return r

    return gf_strip(r)
