def gcdext(a, b):
    if not a or not b:
        g = abs(a) or abs(b)
        if not g:
            return (0, 0, 0)
        return (g, a // g, b // g)

    # The cofactors of the Euclidean algorithm are the smallest ones: x is the
    # inverse of a/g modulo b/g of least absolute value.
    g = math.gcd(a, b)
    m = abs(b) // g
    n = abs(a) // g
    x = pow(n, -1, m)
    if 2*x > m:
        x -= m
    y = (1 - n*x) // m

    return (g, x if a > 0 else -x, y if b > 0 else -y)
