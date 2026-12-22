def _gf_div_packed(
    f: dup[MPZ], g: dup[MPZ], inv: MPZ, m: MPZ, p: MPZ
) -> tuple[dup[MPZ], dup[MPZ]]:
    """
    Divide ``f`` by ``g`` in ``GF(p)[x]`` with coefficients in ``[0, m]``.

    ``inv`` is the inverse of the leading coefficient of ``g`` and the degree of
    ``f`` is at least that of ``g``. Kronecker substitution: every coefficient
    has a field of ``w`` bytes in one big integer, so that a multiple of ``g``
    is added with one operation. The remainder can have leading zeros.
    """
    df = len(f) - 1
    dg = len(g) - 1

    # Every step adds at most p*m to a field: fields never carry into the next.
    w = (m + (df - dg + 1)*p*m).bit_length()//8 + 1
    s = 8*w
    mask = (1 << s) - 1

    a = int.from_bytes(b''.join([c.to_bytes(w, 'big') for c in f]), 'big')
    b = int.from_bytes(b''.join([c.to_bytes(w, 'big') for c in g]), 'big')
    q = []

    for k in range(s*(df - dg), -1, -s):
        c = ((a >> (k + s*dg)) & mask)*inv % p
        q.append(c)

        if c:
            a += (p - c)*b << k

    r = (a & ((1 << s*dg) - 1)).to_bytes(w*dg, 'big')

    return q, [int.from_bytes(r[i:i + w], 'big') % p for i in range(0, w*dg, w)]


def gf_div(
    f: dup[MPZ], g: dup[MPZ], p: MPZ, K: Domain[MPZ]
) -> tuple[dup[MPZ], dup[MPZ]]:
    """
    Division with remainder in ``GF(p)[x]``.

    Given univariate polynomials ``f`` and ``g`` with coefficients in a
    finite field with ``p`` elements, returns polynomials ``q`` and ``r``
    (quotient and remainder) such that ``f = q*g + r``.

    Consider polynomials ``x**3 + x + 1`` and ``x**2 + x`` in GF(2)::

       >>> from sympy.polys.domains import ZZ
       >>> from sympy.polys.galoistools import gf_div, gf_add_mul

       >>> gf_div(ZZ.map([1, 0, 1, 1]), ZZ.map([1, 1, 0]), 2, ZZ)
       ([1, 1], [1])

    As result we obtained quotient ``x + 1`` and remainder ``1``, thus::

       >>> gf_add_mul(ZZ.map([1]), ZZ.map([1, 1]), ZZ.map([1, 1, 0]), 2, ZZ)
       [1, 0, 1, 1]

    References
    ==========

    .. [1] [Monagan93]_
    .. [2] [Gathen99]_

    """
    df = len(f) - 1
    dg = len(g) - 1

    if not g:
        raise ZeroDivisionError("polynomial division")
    elif df < dg:
        return [], f

    try:
        inv = pow(g[0], -1, p)
    except ValueError:
        inv = K.invert(g[0], p)

    dq = df - dg

    if dq == 1:
        # The usual step of the Euclidean algorithm.
        a = f[0]*inv % p

        if not dg:
            return [a, f[1]*inv % p], []

        b = (f[1] - a*g[1])*inv % p
        r = [(f[i] - a*g[i] - b*g[i - 1]) % p for i in range(2, df)]
        r.append((f[df] - b*g[dg]) % p)

        return [a, b], gf_strip(r)

    if dg*dq >= 150 and p > 0 and min(f) >= 0 and min(g) >= 0:
        m = max(p, max(f), max(g))

        if m.bit_length() <= 128:
            q, r = _gf_div_packed(f, g, inv, m, p)
            return q, gf_strip(r)

    h = list(f)
    t = g[1:]
    q = []

    for i in range(dq + 1):
        c = h[i]*inv % p
        q.append(c)

        if c:
            for b in t:
                i += 1
                h[i] -= c*b

    return q, gf_strip([a % p for a in h[dq + 1:]])
