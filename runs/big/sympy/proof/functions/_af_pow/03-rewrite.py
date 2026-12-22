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
    if n == 1:
        return a[:]

    if n < 0:
        inv_form = [0]*len(a)
        for i in range(len(a)):
            inv_form[a[i]] = i
        if n == -1:
            return inv_form
        a = inv_form
        n = -n

    if n == 2:
        return [a[i] for i in a]
    elif n == 3:
        return [a[a[i]] for i in a]
    elif n == 0:
        return list(range(len(a)))

    # Go through the digits of n in base 4: a is the power of the permutation
    # for the digit at hand and b the product so far.
    b = None
    while 1:
        d = n % 4
        n = n // 4
        if d == 1:
            b = [b[i] for i in a] if b else a
        elif d == 2:
            b = [b[a[i]] for i in a] if b else [a[i] for i in a]
        elif d == 3:
            b = [b[a[a[i]]] for i in a] if b else [a[a[i]] for i in a]
        if not n:
            return b
        a = [a[a[a[i]]] for i in a]
