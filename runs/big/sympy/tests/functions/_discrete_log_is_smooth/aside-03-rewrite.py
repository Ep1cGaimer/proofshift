def _discrete_log_is_smooth(n: int, factorbase: list):
    """Try to factor n with respect to a given factorbase.
    Upon success a list of exponents with respect to the factorbase is returned.
    Otherwise None."""
    # Only the ones that divide n now can divide what is left of it later.
    divisors = [p for p in factorbase if not n % p]
    factors = [0]*len(factorbase)
    for p in divisors:
        e = 0
        while n % p == 0: # divide by p as many times as possible
            e += 1
            n = n // p
        if e:
            factors[factorbase.index(p)] = e
    if n != 1:
        return None # the number factors if at the end nothing is left
    return factors
