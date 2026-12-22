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


def _dup_sqr_dense(f: dup[MPZ]) -> dup[MPZ]:
    """The square of a nonempty ``f`` with ``int`` coefficients, leading zeros included."""
    n = len(f)

    if n >= 10:
        # Kronecker substitution: one multiplication of big integers.
        top = max(max(f), -min(f))
        bound = n*top*top

        if bound < 536870912:
            x30 = _dup_pack(f, 30)
            return _dup_unpack(x30*x30, 2*n - 1, 30)
        elif bound < 576460752303423488:
            x60 = _dup_pack(f, 60)
            return _dup_unpack(x60*x60, 2*n - 1, 60)
        elif bound < 664613997892457936451903530140172288:
            x120 = _dup_pack(f, 120)
            return _dup_unpack(x120*x120, 2*n - 1, 120)

    h: list[int] = [0]*(2*n - 1)
    i = 0

    for a in f:
        i += 1

        if a:
            k = 2*i - 2
            h[k] += a*a
            t = a + a

            for b in f[i:]:
                k += 1
                h[k] += t*b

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


def _gf_rem_dense(f: dup[MPZ], g: dup[MPZ], p: MPZ, K: Domain[MPZ]) -> dup[MPZ]:
    """The same as ``gf_rem``."""
    if not g or len(f) < len(g):
        return gf_rem(f, g, p, K)

    h = _gf_eliminate(f, g, K.invert(g[0], p), p)
    return gf_strip([a % p for a in h[len(f) - len(g) + 1:]])


def _gf_sqr_dense(f: dup[MPZ], p: MPZ, K: Domain[MPZ]) -> dup[MPZ]:
    """The same as ``gf_sqr``."""
    if not f:
        return gf_sqr(f, p, K)

    return gf_strip([a % p for a in _dup_sqr_dense(f)])


def _gf_pow_mod_dense(
    f: dup[MPZ], n: MPZ, g: dup[MPZ], p: MPZ, K: Domain[MPZ]
) -> dup[MPZ]:
    """The same as ``gf_pow_mod``."""
    if not n:
        return [K.one]
    elif n == 1:
        return _gf_rem_dense(f, g, p, K)
    elif n == 2:
        return _gf_rem_dense(_gf_sqr_dense(f, p, K), g, p, K)

    h = [K.one]

    while True:
        if n & 1:
            h = _gf_mul_dense(h, f, p, K)
            h = _gf_rem_dense(h, g, p, K)
            n -= 1

        n >>= 1

        if not n:
            break

        f = _gf_sqr_dense(f, p, K)
        f = _gf_rem_dense(f, g, p, K)

    return h


def _gf_pow_pnm1d2(
    f: dup[MPZ], n: int, g: dup[MPZ], b: list[dup[MPZ]], p: MPZ, K: Domain[MPZ]
) -> dup[MPZ]:
    """
    utility function for ``gf_edf_zassenhaus``
    Compute ``f**((p**n - 1) // 2)`` in ``GF(p)[x]/(g)``
    ``f**((p**n - 1) // 2) = (f*f**p*...*f**(p**n - 1))**((p - 1) // 2)``
    """
    f = _gf_rem_dense(f, g, p, K)
    h = f
    r = f
    for i in range(1, n):
        h = gf_frobenius_map(h, g, b, p, K)
        r = _gf_mul_dense(r, h, p, K)
        r = _gf_rem_dense(r, g, p, K)

    res = _gf_pow_mod_dense(r, (p - 1) // 2, g, p, K)
    return res
