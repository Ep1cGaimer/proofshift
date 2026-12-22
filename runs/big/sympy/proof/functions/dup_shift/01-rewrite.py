def _dup_shift_packed(f: dup[Er], a: Er) -> dup[Er]:
    """
    Taylor shift of a nonempty dense polynomial with ``int`` coefficients.

    Kronecker substitution: Horner's scheme for ``f(x + a)`` runs on a big
    integer that has a field of ``w`` bytes for every coefficient in ``x``.
    """
    n = len(f)

    # The coefficients of f(x + a) are at most the sum of all abs(c) for the
    # coefficients c of f times (1 + abs(a))**(n - 1).
    bound = n*max(max(f), -min(f))*(1 + abs(a))**(n - 1)
    w = bound.bit_length()//8 + 1
    s = 8*w
    h = 0

    for c in f:
        h = (h << s) + a*h + c

    # abs(c) <= bound < half for the new coefficients c, so that c + half is
    # nonnegative and fits into w bytes.
    half = 1 << (s - 1)
    h += int.from_bytes(half.to_bytes(w, 'big')*n, 'big')
    t = h.to_bytes(n*w, 'big')

    return [int.from_bytes(t[i:i + w], 'big') - half for i in range(0, n*w, w)]


def dup_shift(f: dup[Er], a: Er, K: Domain[Er]) -> dup[Er]:
    """
    Evaluate efficiently Taylor shift ``f(x + a)`` in ``K[x]``.

    Examples
    ========

    >>> from sympy.polys import ring, ZZ
    >>> R, x = ring("x", ZZ)

    >>> R.dup_shift(x**2 - 2*x + 1, ZZ(2))
    x**2 + 2*x + 1

    """
    n = len(f)

    if not a:
        return f[:]

    if n >= 16 and abs(a) < 100:
        return _dup_shift_packed(f, a)

    # Divide by x - a over and over: the remainders are the coefficients of the
    # result from the last one up.
    if n < 7:
        f = f[:]

        for i in range(n, 1, -1):
            c = f[0]

            for j in range(1, i):
                c = f[j] + a*c
                f[j] = c

        return f

    h: list[Er] = []

    if a == 1:
        for _ in range(n):
            c = K.zero
            f = [c := b + c for b in f]
            h.append(f.pop())
    else:
        for _ in range(n):
            c = K.zero
            f = [c := b + a*c for b in f]
            h.append(f.pop())

    return h[::-1]
