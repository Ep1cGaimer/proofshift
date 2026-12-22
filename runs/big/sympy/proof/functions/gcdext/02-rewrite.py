def gcdext(a, b):
    if not a or not b:
        g = abs(a) or abs(b)
        if not g:
            return (0, 0, 0)
        return (g, a // g, b // g)

    m = abs(a)
    n = abs(b)

    # Only the cofactor of a is followed. The one of b comes from
    # m*x + n*y = g, where the division is exact.
    g, h = m, n
    x, r = 1, 0

    while h:
        q, c = divmod(g, h)
        g, h = h, c
        x, r = r, x - q*r

    y = (g - m*x) // n

    return (g, x if a > 0 else -x, y if b > 0 else -y)
