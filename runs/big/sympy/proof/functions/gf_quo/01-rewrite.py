def _gf_quo_packed(
    f: dup[MPZ], g: dup[MPZ], inv: MPZ, m: MPZ, p: MPZ
) -> dup[MPZ]:
    """
    Quotient in ``GF(p)[x]`` from the ``len(f)`` leading coefficients of both.

    The coefficients are in ``[0, m]`` and ``inv`` is the inverse of ``g[0]``.
    Kronecker substitution: every coefficient has a field of ``w`` bytes in one
    big integer, so that a multiple of ``g`` is added with one operation.
    """
    n = len(f)

    # Every step adds at most p*m to a field: fields never carry into the next.
    w = (m + n*p*m).bit_length()//8 + 1
    s = 8*w
    mask = (1 << s) - 1

    a = int.from_bytes(b''.join([c.to_bytes(w, 'big') for c in f]), 'big')
    b = int.from_bytes(b''.join([c.to_bytes(w, 'big') for c in g]), 'big')
    b <<= s*(n - len(g))
    q = []

    for k in range(s*(n - 1), -1, -s):
        c = ((a >> k) & mask)*inv % p
        q.append(c)

        if c:
            a += (p - c)*b

        # The next step adds b one field further down.
        b >>= s

    return q


def gf_quo(f: dup[MPZ], g: dup[MPZ], p: MPZ, K: Domain[MPZ]) -> dup[MPZ]:
    """
    Compute exact quotient in ``GF(p)[x]``.

    Examples
    ========

    >>> from sympy.polys.domains import ZZ
    >>> from sympy.polys.galoistools import gf_quo

    >>> gf_quo(ZZ.map([1, 0, 1, 1]), ZZ.map([1, 1, 0]), 2, ZZ)
    [1, 1]
    >>> gf_quo(ZZ.map([1, 0, 3, 2, 3]), ZZ.map([2, 2, 2]), 5, ZZ)
    [3, 2, 4]

    """
    df = len(f) - 1
    dg = len(g) - 1

    if not g:
        raise ZeroDivisionError("polynomial division")
    elif df < dg:
        return []

    if p and K.gcd(g[0], p) == 1:
        inv = pow(g[0], -1, p)
    else:
        inv = K.invert(g[0], p)

    # Only the first n coefficients of f and of g matter.
    n = df - dg + 1

    if min(dg, n)*n >= 300 and p > 0 and min(f) >= 0 and min(g) >= 0:
        m = max(p, max(f), max(g))

        if m.bit_length() <= 128:
            return _gf_quo_packed(f[:n], g[:n], inv, m, p)

    h = f[:n]
    t = g[1:n]

    for i in range(n):
        c = h[i]*inv % p
        h[i] = c

        if c:
            for b in t[:n - 1 - i]:
                i += 1
                h[i] -= c*b

    return h
