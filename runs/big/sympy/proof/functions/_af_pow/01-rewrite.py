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
    if n < 0:
        n = -n
        a = _af_invert(a)
        if n == 1:
            return a
    elif n == 0:
        return list(range(len(a)))

    if n == 1:
        return a[:]
    elif n == 2:
        return [a[i] for i in a]
    elif n == 3:
        return [a[a[i]] for i in a]
    elif n == 4:
        return [a[a[a[i]]] for i in a]

    # use binary multiplication
    b = None
    while 1:
        if n & 1:
            if b is None:
                b = a
            else:
                b = [b[i] for i in a]
            n -= 1
            if not n:
                return b
        if n % 4 == 0:
            a = [a[a[a[i]]] for i in a]
            n = n // 4
        else:
            a = [a[i] for i in a]
            n = n // 2
