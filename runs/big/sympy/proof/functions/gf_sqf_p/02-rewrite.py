def _gf_rem_packed(
    f: dup[MPZ], g: dup[MPZ], neg: MPZ, s: int, p: MPZ
) -> dup[MPZ]:
    """
    Remainder in ``GF(p)[x]`` with the coefficients packed in big integers.

    Every coefficient gets a field of ``s`` bits, the leading one the lowest.
    ``neg`` is minus the inverse of the leading coefficient of ``g``. A step adds
    a multiple of ``g`` that makes the lowest field zero modulo ``p`` and drops
    that field. The fields stay nonnegative and below ``2**s``.
    """
    a = 0
    b = 0

    for c in reversed(f):
        a = (a << s) + c

    for c in reversed(g):
        b = (b << s) + c

    for _ in range(len(f) - len(g) + 1):
        c = a - ((a >> s) << s)
        a = (a + c*neg % p*b) >> s

    h: dup[MPZ] = []

    for _ in range(len(g) - 1):
        c = a >> s
        h.append((a - (c << s)) % p)
        a = c

    return gf_strip(h)


def _gf_rem(f: dup[MPZ], g: dup[MPZ], p: MPZ, K: Domain[MPZ]) -> dup[MPZ]:
    """
    Compute polynomial remainder in ``GF(p)[x]``.
    """
    dg = len(g) - 1
    n = len(f) - dg

    if dg < 1:
        return gf_div(f, g, p, K)[1]

    if n < 1:
        return f

    if n == 1:
        a = f[0]*K.invert(g[0], p) % p

        return gf_strip([(f[i] - a*g[i]) % p for i in range(1, dg + 1)])

    if n == 2:
        # The usual step of the Euclidean algorithm.
        inv = K.invert(g[0], p)
        a = f[0]*inv % p
        b = (f[1] - a*g[1])*inv % p
        h = [(f[i] - a*g[i] - b*g[i - 1]) % p for i in range(2, dg + 1)]
        h.append((f[dg + 1] - b*g[dg]) % p)

        return gf_strip(h)

    if dg >= 4 and n*dg >= 30 and p > 0 and min(f) >= 0 and min(g) >= 0:
        # No field gets above this.
        b = max(f) + n*p*max(g)

        if b < 65536:
            return _gf_rem_packed(f, g, -K.invert(g[0], p) % p, 16, p)
        elif b < 16777216:
            return _gf_rem_packed(f, g, -K.invert(g[0], p) % p, 24, p)
        elif b < 4294967296:
            return _gf_rem_packed(f, g, -K.invert(g[0], p) % p, 32, p)
        elif b < 281474976710656:
            return _gf_rem_packed(f, g, -K.invert(g[0], p) % p, 48, p)
        elif b < 18446744073709551616:
            return _gf_rem_packed(f, g, -K.invert(g[0], p) % p, 64, p)
        elif n*dg >= 100 and b < 340282366920938463463374607431768211456:
            return _gf_rem_packed(f, g, -K.invert(g[0], p) % p, 128, p)

    return gf_div(f, g, p, K)[1]


def gf_sqf_p(f: dup[MPZ], p: MPZ, K: Domain[MPZ]) -> bool:
    """
    Return ``True`` if ``f`` is square-free in ``GF(p)[x]``.

    Examples
    ========

    >>> from sympy.polys.domains import ZZ
    >>> from sympy.polys.galoistools import gf_sqf_p

    >>> gf_sqf_p(ZZ.map([3, 2, 4]), 5, ZZ)
    True
    >>> gf_sqf_p(ZZ.map([2, 4, 4, 2, 2, 1, 4]), 5, ZZ)
    False

    """
    _, f = gf_monic(f, p, K)

    if not f:
        return True

    g = gf_diff(f, p, K)

    # The Euclidean algorithm, as in gf_gcd.
    while g:
        f, g = g, _gf_rem(f, g, p, K)

    return gf_monic(f, p, K)[1] == [K.one]
