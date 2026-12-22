def _dup_pack(f: dup[MPZ], w: int) -> int:
    """The value of ``f`` at ``2**w``, for ``int`` coefficients."""
    x = 0

    for c in f:
        x = (x << w) + c

    return x


def _dup_unpack(x: int, n: int, w: int) -> dup[MPZ]:
    """The ``n`` coefficients, less than ``2**(w - 1)`` in size, with ``x`` as their value at ``2**w``."""
    half = 1 << (w - 1)
    h: list[int] = []

    for _ in range(n):
        x += half
        q = x >> w
        h.append(x - (q << w) - half)
        x = q

    return h[::-1]


def _dup_conv(f: dup[MPZ], g: dup[MPZ]) -> dup[MPZ]:
    """The product of nonempty ``f`` and ``g`` with ``int`` coefficients, leading zeros included."""
    n = len(f)
    m = len(g)

    if n >= 8 and m >= 8:
        # Kronecker substitution: one multiplication of big integers.
        bound = n*max(max(f), -min(f))*max(max(g), -min(g))

        if bound < 536870912:
            return _dup_unpack(_dup_pack(f, 30)*_dup_pack(g, 30), n + m - 1, 30)
        elif bound < 576460752303423488:
            return _dup_unpack(_dup_pack(f, 60)*_dup_pack(g, 60), n + m - 1, 60)
        elif bound < 664613997892457936451903530140172288:
            return _dup_unpack(_dup_pack(f, 120)*_dup_pack(g, 120), n + m - 1, 120)

    h: list[int] = [0]*(n + m - 1)
    i = 0

    for a in f:
        if a:
            k = i

            for b in g:
                h[k] += a*b
                k += 1
        i += 1

    return h


def _gf_eliminate(f: dup[MPZ], g: dup[MPZ], inv: MPZ, p: MPZ) -> dup[MPZ]:
    """
    Division of ``f`` by a nonempty ``g`` that is not longer than ``f``, row by row.

    ``inv`` is the inverse of ``g[0]``. The result holds the coefficients of
    the quotient, then those of the remainder, not reduced modulo ``p`` yet.
    """
    h = list(f)
    tail = g[1:]
    i = 0

    for _ in range(len(f) - len(g) + 1):
        q = h[i]*inv % p
        h[i] = q
        i += 1

        if q:
            k = i

            for b in tail:
                h[k] -= q*b
                k += 1

    return h


def _gf_mul_dense(f: dup[MPZ], g: dup[MPZ], p: MPZ, K: Domain[MPZ]) -> dup[MPZ]:
    """The same as ``gf_mul``."""
    if not f or not g:
        return gf_mul(f, g, p, K)

    if len(f) <= len(g):
        c = _dup_conv(f, g)
    else:
        c = _dup_conv(g, f)

    r = [a % p for a in c]

    if r[0]:
        return r

    return gf_strip(r)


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

    s0: dup[MPZ] = [K.invert(p0, p)]
    s1: dup[MPZ] = []
    t0: dup[MPZ] = []

    # The last inverse is kept: the leading coefficient of r1 is mostly 1.
    lead = p1
    lead_inv = K.invert(p1, p)
    t1: dup[MPZ] = [lead_inv]

    while True:
        k = len(r0) - len(r1) + 1

        if r1 and k > 0:
            if r1[0] != lead:
                lead = r1[0]
                lead_inv = K.invert(lead, p)

            h = _gf_eliminate(r0, r1, lead_inv, p)
            Q = h[:k]
            R = gf_strip([a % p for a in h[k:]])
        else:
            Q, R = gf_div(r0, r1, p, K)

        if not R:
            break

        lc = R[0]
        inv = K.invert(lc, p)

        r0 = r1

        if lc == 1:
            r1 = R
        else:
            r1 = gf_mul_ground(R, inv, p, K)

        s = gf_sub(s0, _gf_mul_dense(s1, Q, p, K), p, K)
        t = gf_sub(t0, _gf_mul_dense(t1, Q, p, K), p, K)

        s0 = s1
        s1 = gf_mul_ground(s, inv, p, K)
        t0 = t1
        t1 = gf_mul_ground(t, inv, p, K)

    return s1, t1, r1
