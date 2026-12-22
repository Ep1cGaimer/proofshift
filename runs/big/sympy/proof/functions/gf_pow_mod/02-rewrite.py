def _gf_sqr_dense(f: dup[MPZ], p: MPZ, K: Domain[MPZ]) -> dup[MPZ]:
    """
    Square a polynomial in ``GF(p)[x]``, as ``gf_sqr`` does.
    """
    df = len(f) - 1
    dh = 2*df
    h = [K.zero]*(dh + 1)

    for i in range(dh + 1):
        c = K.zero

        for j in range(i - df if i > df else 0, (i + 1)//2):
            c += f[j]*f[i - j]

        c += c

        if i % 2 == 0:
            a = f[i//2]
            c += a*a

        h[i] = c % p

    return gf_strip(h)


def _gf_rem_inv(
    f: dup[MPZ], g: dup[MPZ], inv: MPZ, known: bool, p: MPZ, K: Domain[MPZ]
) -> tuple[dup[MPZ], MPZ, bool]:
    """
    Remainder of ``f`` by ``g`` in ``GF(p)[x]``.

    ``inv`` is the inverse of the leading coefficient of ``g`` if it is
    ``known``. Returns it with the remainder, for the next division by ``g``.
    """
    if not g:
        raise ZeroDivisionError("polynomial division")

    df = len(f) - 1
    dg = len(g) - 1

    if df < dg:
        return f, inv, known

    if not known:
        inv = K.invert(g[0], p)

    dq = df - dg
    h = f[:]

    # First the quotient, then the remainder. h[j] is a coefficient of the
    # quotient for j <= dq.
    for i in range(dq + 1):
        c = h[i]

        for j in range(i - dg if i > dg else 0, i):
            c -= h[j]*g[i - j]

        h[i] = c*inv % p

    for i in range(dq + 1, df + 1):
        c = h[i]

        for j in range(i - dg if i > dg else 0, dq + 1):
            c -= h[j]*g[i - j]

        h[i] = c % p

    return gf_strip(h[dq + 1:]), inv, True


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
    if not n:
        return [K.one]
    elif n == 1:
        return gf_rem(f, g, p, K)
    elif n == 2:
        return gf_rem(_gf_sqr_dense(f, p, K), g, p, K)

    h = [K.one]
    inv = K.zero
    known = False

    while True:
        if n & 1:
            h = gf_mul(h, f, p, K)
            h, inv, known = _gf_rem_inv(h, g, inv, known, p, K)
            n -= 1

        n >>= 1

        if not n:
            break

        f = _gf_sqr_dense(f, p, K)
        f, inv, known = _gf_rem_inv(f, g, inv, known, p, K)

    return h
