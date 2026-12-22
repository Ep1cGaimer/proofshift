def _af_pow(a, n):
    """
    Routine for finding powers of a permutation.

    Examples
    ========

    >>> from sympy.combinatorics import Permutation
    >>> from sympy.combinatorics.permutations import _af_pow
    >>> p = Permutation([2, 0, 3, 1])
    >>> p.order()
    4
    >>> _af_pow(p._array_form, 4)
    [0, 1, 2, 3]
    """
    if n == 2:
        return [a[i] for i in a]
    if n == 1:
        return a[:]
    if n == 3:
        return [a[a[i]] for i in a]

    if n == 0:
        return list(range(len(a)))

    if n < 0:
        # The inverse, as in _af_invert.
        c = [0]*len(a)
        for j, k in enumerate(a):
            c[k] = j
        if n == -1:
            return c
        a = c
        n = -n
        if n == 2:
            return [a[i] for i in a]
        if n == 3:
            return [a[a[i]] for i in a]

    if n == 4:
        return [a[a[a[i]]] for i in a]

    if a and min(a) >= 0:
        # Go through the digits of n in base 4: a is the power of the
        # permutation for the digit at hand and b the product so far.
        while n % 4 == 0:
            a = [a[a[a[i]]] for i in a]
            n = n // 4

        d = n % 4

        if d == 1:
            b = a[:]
        elif d == 2:
            b = [a[i] for i in a]
        else:
            b = [a[a[i]] for i in a]

        n = n // 4

        while n:
            a = [a[a[a[i]]] for i in a]
            d = n % 4

            if d == 1:
                b = [b[i] for i in a]
            elif d == 2:
                b = [b[a[i]] for i in a]
            elif d == 3:
                b = [b[a[a[i]]] for i in a]

            n = n // 4

        return b

    # Negative entries count from the end: use binary multiplication.
    b = list(range(len(a)))
    while 1:
        if n & 1:
            b = [b[i] for i in a]
            n -= 1
            if not n:
                break
        if n % 4 == 0:
            a = [a[a[a[i]]] for i in a]
            n = n // 4
        elif n % 2 == 0:
            a = [a[i] for i in a]
            n = n // 2
    return b
