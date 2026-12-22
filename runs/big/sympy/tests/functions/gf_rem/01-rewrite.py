def _gf_rem_packed(
    f: dup[MPZ], g: dup[MPZ], inv: MPZ, m: MPZ, p: MPZ
) -> dup[MPZ]:
    """
    Remainder of ``f`` by ``g`` in ``GF(p)[x]``, coefficients in ``[0, m]``.

    ``inv`` is the inverse of the leading coefficient of ``g`` and the degree of
    ``f`` is at least that of ``g``. Kronecker substitution: every coefficient
    has a field of ``w`` bytes in one big integer, so that a multiple of ``g``
    is added with one operation. The result can have leading zeros.
    """
    df = len(f) - 1
    dg = len(g) - 1

    # Every step adds at most p*m to a field: fields never carry into the next.
    w = (m + (df - dg + 1)*p*m).bit_length()//8 + 1
    s = 8*w
    mask = (1 << s) - 1

    a = int.from_bytes(b''.join([c.to_bytes(w, 'big') for c in f]), 'big')
    b = int.from_bytes(b''.join([c.to_bytes(w, 'big') for c in g]), 'big')

    for k in range(s*(df - dg), -1, -s):
        c = ((a >> (k + s*dg)) & mask)*inv % p

        if c:
            a += (p - c)*b << k

    r = (a & ((1 << s*dg) - 1)).to_bytes(w*dg, 'big')

    return [int.from_bytes(r[i:i + w], 'big') % p for i in range(0, w*dg, w)]


def gf_rem(f: dup[MPZ], g: dup[MPZ], p: MPZ, K: Domain[MPZ]) -> dup[MPZ]:
    """
    Compute polynomial remainder in ``GF(p)[x]``.

    Examples
    ========

    >>> from sympy.polys.domains import ZZ
    >>> from sympy.polys.galoistools import gf_rem

    >>> gf_rem(ZZ.map([1, 0, 1, 1]), ZZ.map([1, 1, 0]), 2, ZZ)
    [1]

    """
    df = len(f) - 1
    dg = len(g) - 1

    if not g:
        raise ZeroDivisionError("polynomial division")
    elif df < dg:
        return f

    dq = df - dg

    if p and K.gcd(g[0], p) == 1:
        inv = pow(g[0], -1, p)
    else:
        inv = K.invert(g[0], p)

    if not dg:
        return []

    if dq == 1:
        # The usual step of the Euclidean algorithm.
        a = f[0]*inv % p
        b = (f[1] - a*g[1])*inv % p
        r = [(f[i] - a*g[i] - b*g[i - 1]) % p for i in range(2, df)]
        r.append((f[df] - b*g[dg]) % p)

        return gf_strip(r)

    if dg*dq >= 150 and p > 0 and min(f) >= 0 and min(g) >= 0:
        m = max(p, max(f), max(g))

        if m.bit_length() <= 128:
            return gf_strip(_gf_rem_packed(f, g, inv, m, p))

    h = list(f)
    t = g[1:]

    for i in range(dq + 1):
        c = h[i]*inv % p

        if c:
            for b in t:
                i += 1
                h[i] -= c*b

    return gf_strip([a % p for a in h[dq + 1:]])
