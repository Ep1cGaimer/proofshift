def dup_trunc(f: dup[Eeuclid], p: Eeuclid, K: Domain[Eeuclid]) -> dup[Eeuclid]:
    """
    Reduce a ``K[x]`` polynomial modulo a constant ``p`` in ``K``.

    Examples
    ========

    >>> from sympy.polys import ring, ZZ
    >>> R, x = ring("x", ZZ)

    >>> R.dup_trunc(2*x**3 + 3*x**2 + 5*x + 7, ZZ(3))
    -x**3 - x + 1

    """
    if not f:
        return []

    # The residue of least absolute value, p//2 rather than -p//2.
    # Most coefficients are residues of this kind already.
    h = p//2
    l = h - p
    g = [ c if l < c <= h else b - p if (b := c % p) > h else b for c in f ]

    if g[0]:
        return g
    else:
        return dup_strip(g, K)
