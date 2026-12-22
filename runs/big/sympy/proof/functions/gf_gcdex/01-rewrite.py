def gf_gcdex(
    f: dup[MPZ], g: dup[MPZ], p: MPZ, K: Domain[MPZ]
) -> tuple[dup[MPZ], dup[MPZ], dup[MPZ]]:
    """
    Extended Euclidean Algorithm in ``GF(p)[x]``.

    Given polynomials ``f`` and ``g`` in ``GF(p)[x]``, computes polynomials
    ``s``, ``t`` and ``h``, such that ``h = gcd(f, g)`` and ``s*f + t*g = h``.
    The typical application of EEA is solving polynomial diophantine equations.

    Consider polynomials ``f = (x + 7) (x + 1)``, ``g = (x + 7) (x**2 + 1)``
    in ``GF(11)[x]``. Application of Extended Euclidean Algorithm gives::

       >>> from sympy.polys.domains import ZZ
       >>> from sympy.polys.galoistools import gf_gcdex, gf_mul, gf_add

       >>> s, t, g = gf_gcdex(ZZ.map([1, 8, 7]), ZZ.map([1, 7, 1, 7]), 11, ZZ)
       >>> s, t, g
       ([5, 6], [6], [1, 7])

    As result we obtained polynomials ``s = 5*x + 6`` and ``t = 6``, and
    additionally ``gcd(f, g) = x + 7``. This is correct because::

       >>> S = gf_mul(s, ZZ.map([1, 8, 7]), 11, ZZ)
       >>> T = gf_mul(t, ZZ.map([1, 7, 1, 7]), 11, ZZ)

       >>> gf_add(S, T, 11, ZZ) == [1, 7]
       True

    References
    ==========

    .. [1] [Gathen99]_

    """
    if not (f or g):
        return [K.one], [], []

    p0, r0 = gf_monic(f, p, K)
    p1, r1 = gf_monic(g, p, K)

    if not f:
        return [], [K.invert(p1, p)], r1
    if not g:
        return [K.invert(p0, p)], [], r0

    # K.invert(a, p) is pow(a, -1, p) if a is invertible.
    try:
        if p <= 0:
            raise ValueError
        s0: dup[MPZ] = [pow(p0, -1, p)]
    except ValueError:
        s0 = [K.invert(p0, p)]

    try:
        if p <= 0:
            raise ValueError
        t1: dup[MPZ] = [pow(p1, -1, p)]
    except ValueError:
        t1 = [K.invert(p1, p)]

    s1: dup[MPZ] = []
    t0: dup[MPZ] = []

    while True:
        n = len(r1)

        if len(r0) == n + 1 and n > 1 and r0[0] == 1 and r1[0] == 1:
            # The usual step: r1 is monic and the quotient is x + b.
            b = (r0[1] - r1[1]) % p
            R = [(r0[i] - r1[i] - b*r1[i - 1]) % p for i in range(2, n)]
            R.append((r0[n] - b*r1[n - 1]) % p)

            if not R[0]:
                R = gf_strip(R)

                if not R:
                    break

            lc = R[0]

            if lc == 1:
                inv = lc
                r0, r1 = r1, R
            else:
                try:
                    inv = pow(lc, -1, p)
                except ValueError:
                    inv = K.invert(lc, p)

                r0, r1 = r1, [inv*a % p for a in R]

            # s0 - s1*(x + b) and t0 - t1*(x + b), multiplied by inv.
            m = len(s1)

            if m:
                k = max(len(s0), m + 1)
                u = [K.zero]*(k - len(s0)) + s0
                v = [K.zero]*(k - m) + s1
                s = [(u[i] - v[i + 1] - b*v[i]) * inv % p for i in range(k - 1)]
                s.append((u[-1] - b*v[-1]) * inv % p)
            else:
                s = [a*inv % p for a in s0]

            m = len(t1)

            if m:
                k = max(len(t0), m + 1)
                u = [K.zero]*(k - len(t0)) + t0
                v = [K.zero]*(k - m) + t1
                t = [(u[i] - v[i + 1] - b*v[i]) * inv % p for i in range(k - 1)]
                t.append((u[-1] - b*v[-1]) * inv % p)
            else:
                t = [a*inv % p for a in t0]

            s0, s1 = s1, s if not s or s[0] else gf_strip(s)
            t0, t1 = t1, t if not t or t[0] else gf_strip(t)
            continue

        if len(r0) == n and n > 1 and r0[0] == 1 and r1[0] == 1:
            # The quotient is 1.
            R = [(r0[i] - r1[i]) % p for i in range(1, n)]

            if not R[0]:
                R = gf_strip(R)

                if not R:
                    break

            lc = R[0]

            if lc == 1:
                inv = lc
                r0, r1 = r1, R
            else:
                try:
                    inv = pow(lc, -1, p)
                except ValueError:
                    inv = K.invert(lc, p)

                r0, r1 = r1, [inv*a % p for a in R]

            s = gf_sub(s0, s1, p, K)
            t = gf_sub(t0, t1, p, K)

            s0, s1 = s1, [inv*a % p for a in s]
            t0, t1 = t1, [inv*a % p for a in t]
            continue

        Q, R = gf_div(r0, r1, p, K)

        if not R:
            break

        (lc, r1), r0 = gf_monic(R, p, K), r1

        inv = K.invert(lc, p)

        s = gf_sub_mul(s0, s1, Q, p, K)
        t = gf_sub_mul(t0, t1, Q, p, K)

        s1, s0 = gf_mul_ground(s, inv, p, K), s1
        t1, t0 = gf_mul_ground(t, inv, p, K), t1

    return s1, t1, r1
