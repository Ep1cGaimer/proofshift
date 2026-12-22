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


def _dup_conv(f: dup[Er], g: dup[Er]) -> dup[Er]:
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


def dup_sub_mul(f: dup[Er], g: dup[Er], h: dup[Er], K: Domain[Er]) -> dup[Er]:
    """
    Returns ``f - g*h`` where ``f, g, h`` are in ``K[x]``.

    Examples
    ========

    >>> from sympy.polys import ring, ZZ
    >>> R, x = ring("x", ZZ)

    >>> R.dup_sub_mul(x**2 - 1, x - 2, x + 2)
    3

    """
    if K.is_ZZ:
        n = len(g)
        m = len(h)

        if 0 < n < 100 and 0 < m < 100:
            # The loop over the shorter one goes outside.
            if n <= m:
                p = _dup_conv(g, h)
            else:
                p = _dup_conv(h, g)

            if not p[0]:
                p = dup_strip(p, K)

            return dup_sub(f, p, K)

    return dup_sub(f, dup_mul(g, h, K), K)
