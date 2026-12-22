def _dup_zz_hensel_lift_add(r, f, g, K):
    """
    Add ``f*g`` to the list ``r`` in place, aligned at the constant term.
    """
    n, m = len(f), len(g)

    if n >= 12 and m >= 12:
        h = dup_mul(f, g, K)
        i = len(r) - len(h)

        for a in h:
            r[i] += a
            i += 1

        return

    if n > m:
        f, g = g, f

    i = len(r) - n - m + 1

    for a in f:
        if a:
            j = i
            for b in g:
                r[j] += a*b
                j += 1
        i += 1


def _dup_zz_hensel_lift_div(f, h, m, K):
    """
    Divide the list ``f`` by a monic ``h`` modulo ``m``.

    The quotient has coefficients in ``[0, m)``. The remainder is not reduced
    and can have leading zeros, there are ``len(h) - 1`` of its coefficients if
    ``f`` has as many.
    """
    n = len(f) - len(h) + 1

    if n <= 0:
        return [], f

    k = len(h) - 1

    if n*k >= 200:
        q, r = gf_div([ a % m for a in f ], [ a % m for a in h ], m, K)
        return q, [K.zero]*(k - len(r)) + r

    r = f[:]
    t = h[1:]

    for i in range(n):
        r[i] = c = r[i] % m

        if c:
            for b in t:
                i += 1
                r[i] -= c*b

    return r[:n], r[n:]


def _dup_zz_hensel_lift_last(m, M, f, g, h, s, t, K):
    """
    The last step of the Hensel lifting: ``G`` and ``H`` modulo ``M``.

    ``m`` divides ``M`` and ``M`` divides ``m**2``. As in ``dup_zz_hensel_step``,
    ``G`` and ``H`` are ``g`` and ``h`` plus ``m`` times a correction, which is
    computed modulo ``M/m``. The factors modulo ``M`` are unique, so that they
    are those of ``dup_zz_hensel_step`` reduced modulo ``M``. ``S`` and ``T``
    are not needed. Returns ``None`` if the arguments do not have this form.
    """
    lg = len(g)
    lh = len(h)
    n = lg + lh - 1
    u = M // m

    if m < 2 or u < 2 or len(f) != n or h[0] != 1:
        return None

    half = M // 2

    # e = (f - g*h)/m
    r = [K.zero]*n
    _dup_zz_hensel_lift_add(r, g, h, K)
    e = [ a - b for a, b in zip(f, r) ]

    for a in e:
        if a % m:
            return None

    if any(e):
        e = [ a // m % u for a in e ]

        # Divide s*e by h and correct h by the remainder.
        r = [K.zero]*(len(s) + n - 1)
        _dup_zz_hensel_lift_add(r, s, e, K)
        q, r = _dup_zz_hensel_lift_div(r, h, u, K)

        k = lh - len(r)
        H = h[:k] + [ (a + m*b) % M for a, b in zip(h[k:], r) ]

        # Correct g by t*e + q*g, which has no higher terms modulo u.
        r = [K.zero]*max(len(t) + n - 1, len(q) + n)
        _dup_zz_hensel_lift_add(r, t, e, K)
        _dup_zz_hensel_lift_add(r, q, g, K)
        k = len(r) - lg

        for a in r[:k]:
            if a % u:
                return None

        G = [ (a + m*b) % M for a, b in zip(g, r[k:]) ]
    else:
        G = [ a % M for a in g ]
        H = h

    G = [ a - M if a > half else a for a in G ]
    H = [ a - M if (a := b % M) > half else a for b in H ]

    return dup_strip(G, K), H


def dup_zz_hensel_lift(p, f, f_list, l, K):
    r"""
    Multifactor Hensel lifting in `Z[x]`.

    Given a prime `p`, polynomial `f` over `Z[x]` such that `lc(f)`
    is a unit modulo `p`, monic pair-wise coprime polynomials `f_i`
    over `Z[x]` satisfying::

        f = lc(f) f_1 ... f_r (mod p)

    and a positive integer `l`, returns a list of monic polynomials
    `F_1,\ F_2,\ \dots,\ F_r` satisfying::

       f = lc(f) F_1 ... F_r (mod p**l)

       F_i = f_i (mod p), i = 1..r

    References
    ==========

    .. [1] [Gathen99]_

    """
    r = len(f_list)
    lc = dup_LC(f, K)

    if r == 1:
        F = dup_mul_ground(f, K.gcdex(lc, p**l)[0], K)
        return [ dup_trunc(F, p**l, K) ]

    m = p
    k = r // 2
    if l < 1:
        raise ValueError("l must be positive")
    d = int(l - 1).bit_length()

    g = gf_from_int_poly([lc], p)

    for f_i in f_list[:k]:
        g = gf_mul(g, gf_from_int_poly(f_i, p), p, K)

    h = gf_from_int_poly(f_list[k], p)

    for f_i in f_list[k + 1:]:
        h = gf_mul(h, gf_from_int_poly(f_i, p), p, K)

    s, t, c = gf_gcdex(g, h, p, K)

    # Whether the factors modulo p**l are unique: then they can be computed
    # modulo p**l in the last step, not modulo m**2.
    unique = c == [K.one] and lc % p

    g = gf_to_int_poly(g, p)
    h = gf_to_int_poly(h, p)
    s = gf_to_int_poly(s, p)
    t = gf_to_int_poly(t, p)

    for i in range(1, d + 1):
        if i == d and unique and g and h and s and t:
            q = _dup_zz_hensel_lift_last(m, p**l, f, g, h, s, t, K)

            if q is not None:
                g, h = q
                break

        (g, h, s, t), m = dup_zz_hensel_step(m, f, g, h, s, t, K), m**2

    return dup_zz_hensel_lift(p, g, f_list[:k], l, K) \
        + dup_zz_hensel_lift(p, h, f_list[k:], l, K)
