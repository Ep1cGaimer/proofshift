def _gf_gcd_bytes(f: dup[MPZ], g: dup[MPZ], p: MPZ) -> dup[MPZ]:
    """
    Euclidean algorithm in ``GF(p)[x]`` for a prime ``p <= 11``, without normalization.

    The coefficients are in ``[0, p)`` and those of ``f`` and ``g`` have no
    leading zeros. A polynomial is a string of bytes, one for every coefficient,
    so that a step is a few operations with big integers and a table lookup that
    reduces all the coefficients at once.
    """
    table = (bytes(range(p))*(256//p + 1))[:256]
    inverse = [0] + [pow(c, -1, p) for c in range(1, p)]

    u = bytes(f)
    v = bytes(g)
    a = int.from_bytes(u, 'big')

    while v:
        b = int.from_bytes(v, 'big')
        k = len(u) - len(v)
        inv = p - inverse[v[0]]

        while k > 0:
            # Two steps: a byte gets at most p - 1 + 2*(p - 1)**2 < 256.
            c = u[0]*inv % p

            if len(v) > 1:
                d = (u[1] + c*v[1])*inv % p
            else:
                d = u[1]*inv % p

            a += (c*b << 8) + d*b << 8*(k - 1)
            u = a.to_bytes(len(u), 'big').translate(table).lstrip(b'\0')
            a = int.from_bytes(u, 'big')
            k = len(u) - len(v)

        if not k:
            a += u[0]*inv % p*b
            u = a.to_bytes(len(u), 'big').translate(table).lstrip(b'\0')
            a = int.from_bytes(u, 'big')

        u, v = v, u
        a, b = b, a

    return list(u)


def gf_gcd(f: dup[MPZ], g: dup[MPZ], p: MPZ, K: Domain[MPZ]) -> dup[MPZ]:
    """
    Euclidean Algorithm in ``GF(p)[x]``.

    Examples
    ========

    >>> from sympy.polys.domains import ZZ
    >>> from sympy.polys.galoistools import gf_gcd

    >>> gf_gcd(ZZ.map([3, 2, 4]), ZZ.map([2, 2, 3]), 5, ZZ)
    [1, 3]

    """
    while g:
        n = len(g)

        if n == 1:
            f = g
            break

        k = len(f) - n

        if k == 1:
            if n >= 13 and p in (2, 3, 5, 7, 11) and isinstance(g[0], int):
                if (f[0] and g[0] and min(f) >= 0 and min(g) >= 0
                    and max(f) < p and max(g) < p):
                    f = _gf_gcd_bytes(f, g, p)
                    break

            # The usual step of the Euclidean algorithm.
            c = g[0]

            if c == 1:
                inv = c
            else:
                try:
                    inv = pow(c, -1, p)
                except ValueError:
                    inv = K.invert(c, p)

            a = f[0]*inv % p
            b = (f[1] - a*g[1])*inv % p
            r = [(f[i] - a*g[i] - b*g[i - 1]) % p for i in range(2, n)]
            r.append((f[n] - b*g[-1]) % p)

            f, g = g, r if r[0] else gf_strip(r)
        elif not k:
            c = g[0]

            if c == 1:
                a = f[0]
            else:
                try:
                    a = f[0]*pow(c, -1, p) % p
                except ValueError:
                    a = f[0]*K.invert(c, p) % p

            r = [(f[i] - a*g[i]) % p for i in range(1, n)]
            f, g = g, r if r[0] else gf_strip(r)
        elif k < 0:
            f, g = g, f
        else:
            f, g = g, gf_rem(f, g, p, K)

    return gf_monic(f, p, K)[1]
