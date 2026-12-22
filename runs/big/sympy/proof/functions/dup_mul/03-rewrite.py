def _dup_pack(f: dup[Er], w: int) -> int:
    """The value of ``f`` at ``2**w``, for ``int`` coefficients."""
    x = 0

    for c in f:
        x = (x << w) + c

    return x


def _dup_unpack(x: int, n: int, w: int) -> dup[Er]:
    """The ``n`` coefficients, less than ``2**(w - 1)`` in size, with ``x`` as their value at ``2**w``."""
    half = 1 << (w - 1)
    h: list[int] = []

    for _ in range(n):
        x += half
        q = x >> w
        h.append(x - (q << w) - half)
        x = q

    return h[::-1]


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

    df = len(f)
    dg = len(g)

    if (df < 100 and dg < 100) or not K.is_Exact:
        if df >= 8 and dg >= 8 and K.is_ZZ:
            # Kronecker substitution: one multiplication of big integers.
            bound = df*max(max(f), -min(f))*max(max(g), -min(g))

            if bound < 536870912:
                return dup_strip(_dup_unpack(_dup_pack(f, 30)*_dup_pack(g, 30), df + dg - 1, 30), K)
            elif bound < 576460752303423488:
                return dup_strip(_dup_unpack(_dup_pack(f, 60)*_dup_pack(g, 60), df + dg - 1, 60), K)
            elif bound < 664613997892457936451903530140172288:
                return dup_strip(_dup_unpack(_dup_pack(f, 120)*_dup_pack(g, 120), df + dg - 1, 120), K)

        # Row by row. The additions happen in the same order as in the sums
        # of f[j]*g[i - j] over j.
        h: list[Er] = [K.zero]*(df + dg - 1)
        i = 0

        for a in f:
            if a or not K.is_Exact:
                k = i

                for b in g:
                    h[k] += a*b
                    k += 1
            i += 1

        return dup_strip(h, K)
    else:
        # Use Karatsuba's algorithm (divide and conquer), see e.g.:
        # Joris van der Hoeven, Relax But Don't Be Too Lazy,
        # J. Symbolic Computation, 11 (2002), section 3.1.1.
        n = max(df, dg)
        n2 = n//2

        fl, gl = dup_slice(f, 0, n2, K), dup_slice(g, 0, n2, K)

        fh = dup_rshift(dup_slice(f, n2, n, K), n2, K)
        gh = dup_rshift(dup_slice(g, n2, n, K), n2, K)

        lo, hi = dup_mul(fl, gl, K), dup_mul(fh, gh, K)

        mid = dup_mul(dup_add(fl, fh, K), dup_add(gl, gh, K), K)
        mid = dup_sub(mid, dup_add(lo, hi, K), K)

        return dup_add(dup_add(lo, dup_lshift(mid, n2, K), K),
                       dup_lshift(hi, 2*n2, K), K)
