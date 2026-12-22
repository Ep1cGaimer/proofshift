def _dup_sqr_packed(f: dup[Er]) -> dup[Er]:
    """
    Square a nonempty dense polynomial with ``int`` coefficients.

    Kronecker substitution: every coefficient gets a field of ``w`` bytes in one
    big integer, wide enough for any coefficient of the square, so that a
    single integer multiplication does all the work. The result can have
    leading zeros.
    """
    n = len(f)
    bound = n*max(max(f), -min(f))**2

    # abs(c) <= bound < half for the coefficients c of f and f*f, so that
    # c + half is nonnegative and fits into w bytes.
    w = bound.bit_length()//8 + 1
    half = 1 << (8*w - 1)
    shift = half.to_bytes(w, 'big')

    a = int.from_bytes(b''.join([(c + half).to_bytes(w, 'big') for c in f]), 'big')
    a -= int.from_bytes(shift*n, 'big')

    size = (2*n - 1)*w
    h = (a*a + int.from_bytes(shift*(2*n - 1), 'big')).to_bytes(size, 'big')

    return [int.from_bytes(h[i:i + w], 'big') - half for i in range(0, size, w)]


def dup_sqr(f: dup[Er], K: Domain[Er]) -> dup[Er]:
    """
    Square dense polynomials in ``K[x]``.

    Examples
    ========

    >>> from sympy.polys import ring, ZZ
    >>> R, x = ring("x", ZZ)

    >>> R.dup_sqr(x**2 + 1)
    x**4 + 2*x**2 + 1

    """
    if not f:
        return []

    # Packing pays off unless the coefficients are large.
    if len(f) >= 10 and (max(f) - min(f)).bit_length() <= 4*len(f):
        return dup_strip(_dup_sqr_packed(f), K)

    n = len(f)
    h = [K.zero]*(2*n - 1)
    i = 0

    for a in f:
        if a:
            j = 2*i
            h[j] += a*a
            a += a

            for b in f[i + 1:]:
                j += 1
                h[j] += a*b
        i += 1

    if h[0]:
        return h
    else:
        return dup_strip(h, K)
