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


def _gf_gcd_packed(f: dup[MPZ], g: dup[MPZ], p: MPZ) -> dup[MPZ]:
    """
    Euclidean algorithm in ``GF(p)[x]``, without normalization.

    The coefficients are in ``[0, p)``, those of ``f`` and ``g`` have no leading
    zeros and ``f`` is longer than ``g``. Kronecker substitution: a polynomial
    is a big integer with a field of ``w`` bytes for every coefficient. A step
    adds multiples of the divisor, which keeps the fields nonnegative, and then
    reduces all the fields modulo ``p`` at once: with ``M = ceil(2**k/p)`` the
    quotient of a field ``v`` by ``p`` is ``(v*M) >> k``, and the fields are
    wide enough for ``v*M`` not to carry into the next one.
    """
    # The fields are at most p - 1 after a reduction and at most bound after
    # two more steps.
    bound = (p - 1)*(2*p + 1)
    k = bound.bit_length() + p.bit_length() + 1
    w = (bound.bit_length() + k)//8 + 1
    s = 8*w
    M = -(-(1 << k)//p)
    mask = (1 << s) - 1

    m, n = len(f), len(g)
    a = int.from_bytes(b''.join([c.to_bytes(w, 'big') for c in f]), 'big')
    b = int.from_bytes(b''.join([c.to_bytes(w, 'big') for c in g]), 'big')

    # The bits (v*M) >> k of every field.
    low = int.from_bytes(((1 << (s - k)) - 1).to_bytes(w, 'big')*m, 'big')

    while n > 1:
        d = m - n
        inv = pow(b >> s*(n - 1), -1, p)

        if d == 1:
            # The usual step: the first two coefficients of a go away.
            u = (a >> s*(m - 1))*inv % p
            v = ((a >> s*(m - 2) & mask) + (p - u)*(b >> s*(n - 2) & mask))*inv % p
            a = (a + ((p - u)*b << s) + (p - v)*b) & ((1 << s*(n - 1)) - 1)
        else:
            while d >= 0:
                u = (a >> s*(m - 1)) % p*inv % p
                m -= 1
                a = (a + ((p - u)*b << s*d)) & ((1 << s*m) - 1)
                d -= 1

                if d >= 0 and not d % 2:
                    a -= ((a*M >> k) & low)*p

        a -= ((a*M >> k) & low)*p
        m = (a.bit_length() + s - 1)//s

        if not m:
            break

        a, b, m, n = b, a, n, m

    t = b.to_bytes(w*n, 'big')

    return [int.from_bytes(t[i:i + w], 'big') for i in range(0, w*n, w)]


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
    # Whether the last step was a usual one. Packing pays off only if it is
    # followed by many more of them.
    normal = False
    small = p in (2, 3, 5, 7, 11)

    while g:
        n = len(g)
        k = len(f) - n

        if k == 1 and n > 1:
            if n >= 12 and (small or normal and n >= 22) and isinstance(g[0], int):
                if (f[0] and g[0] and min(f) >= 0 and min(g) >= 0
                    and max(f) < p and max(g) < p):
                    try:
                        if small:
                            f = _gf_gcd_bytes(f, g, p)
                        else:
                            f = _gf_gcd_packed(f, g, p)
                    except ValueError:
                        # A coefficient that is not invertible modulo p.
                        pass
                    else:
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
            normal = True
            continue

        normal = False

        if n == 1:
            f = g
            break

        if k >= 0 and n >= 8 and k != 1 and 4*g.count(0) >= 3*n:
            # Few terms in g: divide with those only.
            c = g[0]

            if c == 1:
                inv = c
            else:
                try:
                    inv = pow(c, -1, p)
                except ValueError:
                    inv = K.invert(c, p)

            t = [(j, g[j]) for j in range(1, n) if g[j]]
            h = f[:]

            for i in range(k + 1):
                c = h[i]*inv % p

                if c:
                    for j, b in t:
                        h[i + j] -= c*b

            r = [a % p for a in h[k + 1:]]
            f, g = g, r if not r or r[0] else gf_strip(r)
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

    if len(f) == 1:
        c = f[0]

        if c == 1:
            return [c]

        try:
            return [pow(c, -1, p)*c % p]
        except ValueError:
            pass

    return gf_monic(f, p, K)[1]
