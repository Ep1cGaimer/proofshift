def _gf_combine_packed(
    f: dup[MPZ], b: list[dup[MPZ]], m: MPZ, p: MPZ
) -> dup[MPZ]:
    """
    Compute ``f(1)*b[1] + f(2)*b[2] + ...`` in ``GF(p)[x]``, ``f(i)`` being the
    coefficient of ``x**i`` in ``f``.

    ``0 <= f(i) <= m`` and the coefficients of the ``b[i]`` have to fit into a
    byte (``ValueError`` if not). Kronecker substitution: every coefficient has a
    field of ``w`` bytes in one big integer. The result can have leading zeros.
    """
    n = len(f)
    w = (255*m*n).bit_length()//8 + 1
    s = 0
    k = 0

    for i in range(1, n):
        a = f[n - 1 - i]

        if a:
            r = b[i]
            t = bytearray(w*len(r))
            t[w - 1::w] = bytes(r)
            s += a*int.from_bytes(t, 'big')

            if len(r) > k:
                k = len(r)

    t = s.to_bytes(w*k, 'big')

    if w == 2:
        return [(256*c + d) % p for c, d in zip(t[::2], t[1::2])]
    elif w == 3:
        return [
            (65536*c + 256*d + e) % p
            for c, d, e in zip(t[::3], t[1::3], t[2::3])
        ]
    else:
        return [int.from_bytes(t[i:i + w], 'big') % p for i in range(0, w*k, w)]


def gf_frobenius_map(
    f: dup[MPZ], g: dup[MPZ], b: list[dup[MPZ]], p: MPZ, K: Domain[MPZ]
) -> dup[MPZ]:
    """
    compute gf_pow_mod(f, p, g, p, K) using the Frobenius map

    Parameters
    ==========

    f, g : polynomials in ``GF(p)[x]``
    b : frobenius monomial base
    p : prime number
    K : domain

    Examples
    ========

    >>> from sympy.polys.domains import ZZ
    >>> from sympy.polys.galoistools import gf_frobenius_monomial_base, gf_frobenius_map
    >>> f = ZZ.map([2, 1, 0, 1])
    >>> g = ZZ.map([1, 0, 2, 1])
    >>> p = 5
    >>> b = gf_frobenius_monomial_base(g, p, ZZ)
    >>> r = gf_frobenius_map(f, g, b, p, ZZ)
    >>> gf_frobenius_map(f, g, b, p, ZZ)
    [4, 0, 3]
    """
    if len(f) >= len(g):
        f = gf_rem(f, g, p, K)
    if not f:
        return []

    n = len(f)
    c = f[-1]

    if n == 1:
        return [c]
    elif n == 2:
        a = f[0]
        h = [a*x % p for x in b[1]] if a else []
    else:
        h = []

        if n >= 8 and p < 256 and isinstance(c, int):
            m = max(f)

            if m < 256 and min(f) >= 0:
                try:
                    h = _gf_combine_packed(f, b, m, p)
                except ValueError:
                    # Some coefficients are not reduced modulo p.
                    pass

        if not h:
            # Add up the multiples of the b[i], aligned at the constant term.
            for i in range(1, n):
                a = f[n - 1 - i]

                if a:
                    r = b[i]
                    k = len(h) - len(r)

                    if not h:
                        h = [a*x for x in r]
                    elif not k:
                        h = [h[j] + a*r[j] for j in range(len(r))]
                    else:
                        if k < 0:
                            h = [K.zero]*-k + h
                            k = 0

                        for x in r:
                            h[k] += a*x
                            k += 1

            h = [x % p for x in h]

    if not h:
        return [c]

    h[-1] = (h[-1] + c) % p

    return h if h[0] else gf_strip(h)
