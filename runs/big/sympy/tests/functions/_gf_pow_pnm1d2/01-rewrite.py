def _gf_pow_pnm1d2_packed(
    f: dup[MPZ], n: int, g: dup[MPZ], b: list[dup[MPZ]], inv: MPZ, p: MPZ
) -> dup[MPZ]:
    """
    The product of ``f**(p**i) mod g`` for ``0 <= i < n`` in ``GF(p)[x]``.

    The coefficients of ``f``, ``g`` and the ``b[i]`` are in ``[0, p)``, ``f`` and
    the ``b[i]`` are shorter than ``g``, ``b[i]`` is ``x**(i*p) mod g`` and ``inv``
    is the inverse of the leading coefficient of ``g``.

    Kronecker substitution: a polynomial is a big integer with a field of ``w``
    bytes for each of the ``d`` coefficients below the degree of ``g``, the
    leading one at the low end. A product is one multiplication, a step of the
    division adds a multiple of ``g`` that makes the lowest field a multiple of
    ``p`` and drops it. Then all the fields are reduced modulo ``p`` at once:
    with ``M = ceil(2**k/p)`` the quotient of a field ``v`` by ``p`` is
    ``(v*M) >> k``, and the fields are wide enough for ``v*M`` not to carry into
    the next one.
    """
    d = len(g) - 1

    # The fields of a product, after the division, are at most bound.
    bound = (2*d - 1)*(p - 1)**2
    k = bound.bit_length() + p.bit_length() + 1
    w = (bound.bit_length() + k)//8 + 1
    s = 8*w
    M = -(-(1 << k)//p)
    mask = (1 << s) - 1
    low = int.from_bytes(((1 << (s - k)) - 1).to_bytes(w, 'little')*d, 'little')
    neg = -inv % p
    zero = bytes(w)

    def pack(c):
        if p < 256:
            t = bytearray(w*d)
            t[w*(d - len(c))::w] = bytes(c)
            return int.from_bytes(t, 'little')
        else:
            t = zero*(d - len(c)) + b''.join([a.to_bytes(w, 'little') for a in c])
            return int.from_bytes(t, 'little')

    e = int.from_bytes(b''.join([a.to_bytes(w, 'little') for a in g]), 'little')

    # The image of x**(d - 1 - j) for the field j.
    base = [pack(b[i]) for i in range(d - 1, 0, -1)]
    base.append(1 << s*(d - 1))

    h = r = pack(f)
    size = w*d

    for _ in range(1, n):
        t = h.to_bytes(size, 'little')

        if p < 256:
            c = t[::w]
        else:
            c = [int.from_bytes(t[i:i + w], 'little') for i in range(0, size, w)]

        h = sum(map(int.__mul__, c, base))
        h -= ((h*M >> k) & low)*p

        r *= h

        for _ in range(d - 1):
            r = r + (r & mask)*neg % p*e >> s

        r -= ((r*M >> k) & low)*p

    t = r.to_bytes(size, 'little')

    if p < 256:
        r = list(t[::w])
    else:
        r = [int.from_bytes(t[i:i + w], 'little') for i in range(0, size, w)]

    return gf_strip(r)


def _gf_pow_pnm1d2(
    f: dup[MPZ], n: int, g: dup[MPZ], b: list[dup[MPZ]], p: MPZ, K: Domain[MPZ]
) -> dup[MPZ]:
    """
    utility function for ``gf_edf_zassenhaus``
    Compute ``f**((p**n - 1) // 2)`` in ``GF(p)[x]/(g)``
    ``f**((p**n - 1) // 2) = (f*f**p*...*f**(p**n - 1))**((p - 1) // 2)``
    """
    f = gf_rem(f, g, p, K)
    d = len(g) - 1

    if n >= 3 and n*d >= 24 and d <= len(b) and isinstance(g[0], int) and p.bit_length()*d <= 1000:
        if min(g) >= 0 and max(g) < p and max(map(len, b[1:d])) <= d:
            if all(min(c) >= 0 and max(c) < p for c in b[1:d] if c):
                try:
                    inv = pow(g[0], -1, p)
                except ValueError:
                    pass
                else:
                    r = _gf_pow_pnm1d2_packed(gf_trunc(f, p), n, g, b, inv, p)
                    return gf_pow_mod(r, (p - 1) // 2, g, p, K)

    h = f
    r = f
    for i in range(1, n):
        h = gf_frobenius_map(h, g, b, p, K)
        r = gf_mul(r, h, p, K)
        r = gf_rem(r, g, p, K)

    res = gf_pow_mod(r, (p - 1) // 2, g, p, K)
    return res
