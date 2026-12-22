def _dup_mul_packed(f: dup[Er], g: dup[Er]) -> dup[Er]:
    """
    Multiply nonempty dense polynomials with ``int`` coefficients.

    Kronecker substitution: every coefficient gets a field of ``w`` bytes in one
    big integer, wide enough for any coefficient of the product, so that a
    single integer multiplication does all the work. The result can have
    leading zeros.
    """
    n, m = len(f), len(g)
    bound = min(n, m)*(max(max(f), -min(f)) or 1)*(max(max(g), -min(g)) or 1)

    # abs(c) <= bound < half for the coefficients c of f, g and f*g, so that
    # c + half is nonnegative and fits into w bytes.
    w = bound.bit_length()//8 + 1
    half = 1 << (8*w - 1)
    shift = half.to_bytes(w, 'big')

    a = int.from_bytes(b''.join([(c + half).to_bytes(w, 'big') for c in f]), 'big')
    b = int.from_bytes(b''.join([(c + half).to_bytes(w, 'big') for c in g]), 'big')
    a -= int.from_bytes(shift*n, 'big')
    b -= int.from_bytes(shift*m, 'big')

    size = (n + m - 1)*w
    h = (a*b + int.from_bytes(shift*(n + m - 1), 'big')).to_bytes(size, 'big')

    return [int.from_bytes(h[i:i + w], 'big') - half for i in range(0, size, w)]


def dup_mul(f: dup[Er], g: dup[Er], K: Domain[Er]) -> dup[Er]:
    """
    Multiply dense polynomials in ``K[x]``.

    Examples
    ========

    >>> from sympy.polys import ring, ZZ
    >>> R, x = ring("x", ZZ)

    >>> R.dup_mul(x - 2, x + 2)
    x**2 - 4

    """
    if f == g:
        return dup_sqr(f, K)

    if not (f and g):
        return []

    # Multiplication is commutative: let g be the shorter operand.
    if len(f) < len(g):
        f, g = g, f

    n, m = len(f), len(g)

    if m == 1:
        b = g[0]
        return dup_strip([a*b for a in f], K)

    if m >= 12:
        # Packing pays off unless the coefficients are large.
        bits = (max(f) - min(f)).bit_length() + (max(g) - min(g)).bit_length()

        if bits <= 8*m:
            return dup_strip(_dup_mul_packed(f, g), K)

        if n >= 100:
            # Use Karatsuba's algorithm (divide and conquer), see e.g.:
            # Joris van der Hoeven, Relax But Don't Be Too Lazy,
            # J. Symbolic Computation, 11 (2002), section 3.1.1.
            n2 = n//2

            fl, gl = dup_slice(f, 0, n2, K), dup_slice(g, 0, n2, K)

            fh = dup_rshift(dup_slice(f, n2, n, K), n2, K)
            gh = dup_rshift(dup_slice(g, n2, n, K), n2, K)

            lo, hi = dup_mul(fl, gl, K), dup_mul(fh, gh, K)

            mid = dup_mul(dup_add(fl, fh, K), dup_add(gl, gh, K), K)
            mid = dup_sub(mid, dup_add(lo, hi, K), K)

            return dup_add(dup_add(lo, dup_lshift(mid, n2, K), K),
                           dup_lshift(hi, 2*n2, K), K)

    h: list[Er] = [K.zero]*(n + m - 1)

    for i, b in enumerate(g):
        if b:
            for a in f:
                h[i] += a*b
                i += 1

    return dup_strip(h, K)
