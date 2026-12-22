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


def _dup_sqr_dense(f: dup[Er]) -> dup[Er]:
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
    if K.is_ZZ:
        if not f:
            return []

        return dup_strip(_dup_sqr_dense(f), K)

    h: list[Er] = []
    df = len(f) - 1

    for i in range(0, 2*df + 1):
        c = K.zero

        jmin = max(0, i - df)
        jmax = min(i, df)

        n = jmax - jmin + 1

        jmax = jmin + n // 2 - 1

        for j in range(jmin, jmax + 1):
            c += f[j]*f[i - j]

        c += c

        if n & 1:
            elem = f[jmax + 1]
            c += elem**2

        h.append(c)

    return dup_strip(h, K)
