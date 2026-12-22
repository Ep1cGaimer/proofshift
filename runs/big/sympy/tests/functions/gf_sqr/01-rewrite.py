def _gf_sqr_packed(f: dup[MPZ], p: MPZ) -> dup[MPZ]:
    """
    Square a nonempty polynomial in ``GF(p)[x]`` with nonnegative coefficients.

    Kronecker substitution: every coefficient gets a field of ``w`` bytes in one
    big integer, wide enough for any coefficient of the square, so that a
    single integer multiplication does all the work. The result can have
    leading zeros.
    """
    n = len(f)
    w = (n*max(f)**2).bit_length()//8 + 1
    a = int.from_bytes(b''.join([c.to_bytes(w, 'big') for c in f]), 'big')

    size = (2*n - 1)*w
    h = (a*a).to_bytes(size, 'big')

    return [int.from_bytes(h[i:i + w], 'big') % p for i in range(0, size, w)]


def gf_sqr(f: dup[MPZ], p: MPZ, K: Domain[MPZ]) -> dup[MPZ]:
    """
    Square polynomials in ``GF(p)[x]``.

    Examples
    ========

    >>> from sympy.polys.domains import ZZ
    >>> from sympy.polys.galoistools import gf_sqr

    >>> gf_sqr([3, 2, 4], 5, ZZ)
    [4, 2, 3, 1, 1]

    """
    if not f:
        return []

    # Packing pays off unless the coefficients are large.
    if len(f) >= 10 and min(f) >= 0 and max(f) < p and p.bit_length() <= 4*len(f):
        return gf_strip(_gf_sqr_packed(f, p))

    n = len(f)
    h = [K.zero]*(2*n - 1)
    i = 0

    for a in f:
        if a:
            j = 2*i
            h[j] += a*a
            a += a

            for b in f[i + 1:]:
                j += 1
                h[j] += a*b
        i += 1

    r = [a % p for a in h]

    if r[0]:
        return r

    return gf_strip(r)
