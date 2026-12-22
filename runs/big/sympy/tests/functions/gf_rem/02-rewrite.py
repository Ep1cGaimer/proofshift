def _gf_rem_packed(
    f: dup[MPZ], g: dup[MPZ], inv: MPZ, m: MPZ, p: MPZ
) -> dup[MPZ]:
    """
    Remainder of ``f`` by ``g`` in ``GF(p)[x]``, coefficients in ``[0, m]``.

    ``inv`` is the inverse of the leading coefficient of ``g`` and the degree of
    ``f`` is at least that of ``g``. Kronecker substitution: every coefficient
    has a field of ``w`` bytes in one big integer, the leading one at the low
    end, so that a step adds a multiple of ``g`` and drops the field that is
    zero modulo ``p``. The result can have leading zeros.
    """
    n = len(f) - len(g) + 1
    k = len(g) - 1

    # Every step adds at most p*m to a field: fields never carry into the next.
    w = (m + n*p*m).bit_length()//8 + 1
    s = 8*w
    mask = (1 << s) - 1

    if m < 256:
        t = bytearray(w*len(f))
        t[::w] = bytes(f)
        a = int.from_bytes(t, 'little')
        t = bytearray(w*len(g))
        t[::w] = bytes(g)
        b = int.from_bytes(t, 'little')
    else:
        a = int.from_bytes(b''.join([c.to_bytes(w, 'little') for c in f]), 'little')
        b = int.from_bytes(b''.join([c.to_bytes(w, 'little') for c in g]), 'little')

    neg = -inv % p

    for _ in range(n):
        a = a + (a & mask)*neg % p*b >> s

    r = a.to_bytes(w*k, 'little')

    if w == 1:
        return [c % p for c in r]
    elif w == 2:
        return [(c + 256*d) % p for c, d in zip(r[::2], r[1::2])]
    elif w == 3:
        return [
            (c + 256*d + 65536*e) % p
            for c, d, e in zip(r[::3], r[1::3], r[2::3])
        ]
    else:
        return [int.from_bytes(r[i:i + w], 'little') % p for i in range(0, w*k, w)]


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
    if not g:
        raise ZeroDivisionError("polynomial division")

    df = len(f)
    dg = len(g) - 1

    if df <= dg:
        return f

    lc = g[0]

    if lc == 1 and p:
        inv = lc
    else:
        try:
            inv = pow(lc, -1, p)
        except ValueError:
            inv = K.invert(lc, p)

    if dg <= 1:
        if not dg:
            return []

        # The remainder is the value of f at the root of g.
        x = -inv*g[1] % p
        r = K.zero

        for a in f:
            r = (r*x + a) % p

        return [r] if r else []

    # The number of steps of the division.
    n = df - dg

    if n == 2:
        # The usual step of the Euclidean algorithm.
        a = f[0]*inv % p
        b = (f[1] - a*g[1])*inv % p
        h = [(f[i] - a*g[i] - b*g[i - 1]) % p for i in range(2, dg + 1)]
        h.append((f[dg + 1] - b*g[dg]) % p)

        return h if h[0] else gf_strip(h)

    if n > 4:
        if dg*n >= 60 and isinstance(lc, int) and p > 0 and min(f) >= 0 and min(g) >= 0:
            m = max(p, max(f), max(g))

            if m < 256 or dg*n >= 100 and m.bit_length() <= 128:
                return gf_strip(_gf_rem_packed(f, g, inv, m, p))

        # Four steps at a time: h has the coefficients that they change.
        g = g + [0, 0, 0]
        k = dg + 4
        h = f[:k]

        while n > 4:
            a = h[0]*inv % p
            b = (h[1] - a*g[1])*inv % p
            c = (h[2] - a*g[2] - b*g[1])*inv % p
            d = (h[3] - a*g[3] - b*g[2] - c*g[1])*inv % p
            h = [
                h[i] - a*g[i] - b*g[i - 1] - c*g[i - 2] - d*g[i - 3]
                for i in range(4, dg + 4)
            ]
            h += f[k:k + 4]
            k += 4
            n -= 4

        f = h
        df = dg + n
    elif n > 1:
        g = g + [0, 0, 0]

    # The last steps, with the coefficients reduced modulo p.
    a = f[0]*inv % p

    if n == 1:
        h = [(f[i] - a*g[i]) % p for i in range(1, df)]
    else:
        b = (f[1] - a*g[1])*inv % p

        if n == 2:
            h = [(f[i] - a*g[i] - b*g[i - 1]) % p for i in range(2, df)]
        else:
            c = (f[2] - a*g[2] - b*g[1])*inv % p

            if n == 3:
                h = [
                    (f[i] - a*g[i] - b*g[i - 1] - c*g[i - 2]) % p
                    for i in range(3, df)
                ]
            else:
                d = (f[3] - a*g[3] - b*g[2] - c*g[1])*inv % p
                h = [
                    (f[i] - a*g[i] - b*g[i - 1] - c*g[i - 2] - d*g[i - 3]) % p
                    for i in range(4, df)
                ]

    return h if h[0] else gf_strip(h)
