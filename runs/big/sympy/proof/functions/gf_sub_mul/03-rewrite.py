def _gf_mul_plain(f: dup[MPZ], g: dup[MPZ], p: MPZ, K: Domain[MPZ]) -> dup[MPZ]:
    """
    Schoolbook product in ``GF(p)[x]``, for short or unreduced polynomials.
    """
    df = gf_degree(f)
    dg = gf_degree(g)

    dh = df + dg
    h = [K.zero] * (dh + 1)

    for i in range(0, dh + 1):
        coeff = K.zero

        for j in range(max(0, i - dg), min(i, df) + 1):
            coeff += f[j] * g[i - j]

        h[i] = coeff % p

    return gf_strip(h)


def _gf_mul_packed(f: dup[MPZ], g: dup[MPZ], s: int, p: MPZ) -> dup[MPZ]:
    """
    Product in ``GF(p)[x]`` by one multiplication of big integers.

    Kronecker substitution: every coefficient gets a field of ``s`` bits, the
    leading one the lowest. The coefficients of ``f`` and ``g`` are not negative
    and those of the product fit in a field.
    """
    a = 0
    b = 0

    for c in reversed(f):
        a = (a << s) + c

    for c in reversed(g):
        b = (b << s) + c

    a *= b
    h: dup[MPZ] = []

    for _ in range(len(f) + len(g) - 1):
        c = a >> s
        h.append((a - (c << s)) % p)
        a = c

    return gf_strip(h)


def _gf_mul(f: dup[MPZ], g: dup[MPZ], p: MPZ, K: Domain[MPZ]) -> dup[MPZ]:
    """
    Multiply polynomials in ``GF(p)[x]``.
    """
    n = len(f)
    m = len(g)

    if m == 2 and n >= 1:
        # The usual quotient of the Euclidean algorithm.
        a = g[0]
        b = g[1]
        h = [f[0]*a % p]
        h += [(f[i]*a + f[i - 1]*b) % p for i in range(1, n)]
        h.append(f[n - 1]*b % p)

        return gf_strip(h)

    if n == 1:
        a = f[0]

        return gf_strip([a*c % p for c in g])

    if n >= 4 and m >= 4 and n*m >= 30 and min(f) >= 0 and min(g) >= 0:
        # No coefficient of the product is above this.
        b = n*max(f)*max(g)

        if b < 65536:
            return _gf_mul_packed(f, g, 16, p)
        elif b < 16777216:
            return _gf_mul_packed(f, g, 24, p)
        elif b < 4294967296:
            return _gf_mul_packed(f, g, 32, p)
        elif b < 281474976710656:
            return _gf_mul_packed(f, g, 48, p)
        elif b < 18446744073709551616:
            return _gf_mul_packed(f, g, 64, p)
        elif n >= 8 and m >= 8 and b < 340282366920938463463374607431768211456:
            return _gf_mul_packed(f, g, 128, p)

    return _gf_mul_plain(f, g, p, K)


def _gf_sub(f: dup[MPZ], g: dup[MPZ], p: MPZ, K: Domain[MPZ]) -> dup[MPZ]:
    """
    Subtract polynomials in ``GF(p)[x]``.
    """
    if not g:
        return f
    if not f:
        return [-b % p for b in g]

    n, m = len(f), len(g)

    if n == m:
        h = [(f[i] - g[i]) % p for i in range(n)]
        return h if h[0] else gf_strip(h)

    if n > m:
        k = n - m
        t = f[k:]
        return f[:k] + [(t[i] - g[i]) % p for i in range(m)]
    else:
        k = m - n
        t = g[k:]
        return [-b % p for b in g[:k]] + [(f[i] - t[i]) % p for i in range(n)]


def gf_sub_mul(
    f: dup[MPZ], g: dup[MPZ], h: dup[MPZ], p: MPZ, K: Domain[MPZ]
) -> dup[MPZ]:
    """
    Compute ``f - g*h`` where ``f``, ``g``, ``h`` in ``GF(p)[x]``.

    Examples
    ========

    >>> from sympy.polys.domains import ZZ
    >>> from sympy.polys.galoistools import gf_sub_mul

    >>> gf_sub_mul([3, 2, 4], [2, 2, 2], [1, 4], 5, ZZ)
    [3, 3, 2, 1]

    """
    return _gf_sub(f, _gf_mul(g, h, p, K), p, K)
