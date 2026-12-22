def _gf_pow_mod_packed(
    f: dup[MPZ], n: int, g: dup[MPZ], inv: MPZ, p: MPZ
) -> dup[MPZ]:
    """
    Compute ``f**n mod g`` in ``GF(p)[x]`` for ``n >= 1``.

    The coefficients of ``f`` and ``g`` are in ``[0, p)``, ``f`` is shorter than
    ``g`` and ``inv`` is the inverse of the leading coefficient of ``g``.

    Kronecker substitution: a polynomial is a big integer with a field of ``w``
    bytes for every coefficient, the leading one at the low end. A product is
    one multiplication, a step of the division adds a multiple of ``g`` that
    makes the lowest field a multiple of ``p`` and drops it. Then all the
    fields are reduced modulo ``p`` at once: with ``M = ceil(2**k/p)`` the
    quotient of a field ``v`` by ``p`` is ``(v*M) >> k``, and the fields are
    wide enough for ``v*M`` not to carry into the next one.
    """
    d = len(g) - 1

    # The fields of a product, after the division, are at most bound.
    bound = (2*d - 1)*(p - 1)**2
    k = bound.bit_length() + p.bit_length() + 1
    w = (bound.bit_length() + k)//8 + 1
    s = 8*w
    M = -(-(1 << k)//p)
    mask = (1 << s) - 1
    low = int.from_bytes(((1 << (s - k)) - 1).to_bytes(w, 'little')*d, 'little')
    neg = -inv % p

    b = int.from_bytes(b''.join([c.to_bytes(w, 'little') for c in g]), 'little')
    a = int.from_bytes(b''.join([c.to_bytes(w, 'little') for c in f]), 'little')
    m = len(f)
    h = 0
    l = 0

    while True:
        if n & 1:
            if l:
                h *= a
                l += m - 1

                for _ in range(l - d):
                    h = h + (h & mask)*neg % p*b >> s

                if l > d:
                    l = d

                h -= ((h*M >> k) & low)*p
            else:
                h, l = a, m

        n >>= 1

        if not n:
            break

        a *= a
        m += m - 1

        for _ in range(m - d):
            a = a + (a & mask)*neg % p*b >> s

        if m > d:
            m = d

        a -= ((a*M >> k) & low)*p

    t = h.to_bytes(w*l, 'little')
    r = [int.from_bytes(t[i:i + w], 'little') for i in range(0, w*l, w)]

    return r if r[0] else gf_strip(r)


def gf_pow_mod(
    f: dup[MPZ], n: MPZ | int, g: dup[MPZ], p: MPZ, K: Domain[MPZ]
) -> dup[MPZ]:
    """
    Compute ``f**n`` in ``GF(p)[x]/(g)`` using repeated squaring.

    Given polynomials ``f`` and ``g`` in ``GF(p)[x]`` and a non-negative
    integer ``n``, efficiently computes ``f**n (mod g)`` i.e. the remainder
    of ``f**n`` from division by ``g``, using the repeated squaring algorithm.

    Examples
    ========

    >>> from sympy.polys.domains import ZZ
    >>> from sympy.polys.galoistools import gf_pow_mod

    >>> gf_pow_mod(ZZ.map([3, 2, 4]), 3, ZZ.map([1, 1]), 5, ZZ)
    []

    References
    ==========

    .. [1] [Gathen99]_

    """
    if n >= 3 and 2 < len(g) <= 1000//p.bit_length() and isinstance(g[0], int) and p > 1:
        if min(g) >= 0 and max(g) < p:
            try:
                inv = pow(g[0], -1, p)
            except ValueError:
                pass
            else:
                f = gf_rem(gf_trunc(f, p), g, p, K)

                if not f:
                    return []

                return _gf_pow_mod_packed(f, int(n), g, inv, p)

    if not n:
        return [K.one]
    elif n == 1:
        return gf_rem(f, g, p, K)
    elif n == 2:
        return gf_rem(gf_sqr(f, p, K), g, p, K)

    h = [K.one]

    while True:
        if n & 1:
            h = gf_mul(h, f, p, K)
            h = gf_rem(h, g, p, K)
            n -= 1

        n >>= 1

        if not n:
            break

        f = gf_sqr(f, p, K)
        f = gf_rem(f, g, p, K)

    return h
