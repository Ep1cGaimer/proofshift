def _discrete_log_exponents(n: int, factorbase: list):
    """
    The exponents of ``n`` with respect to the factorbase, or None.
    """
    factors = [0]*len(factorbase)
    for i, p in enumerate(factorbase):
        while n % p == 0: # divide by p as many times as possible
            factors[i] += 1
            n = n // p
    if n != 1:
        return None # the number factors if at the end nothing is left
    return factors


def _discrete_log_is_smooth(n: int, factorbase: list):
    """Try to factor n with respect to a given factorbase.
    Upon success a list of exponents with respect to the factorbase is returned.
    Otherwise None."""
    if 0 in factorbase:
        return _discrete_log_exponents(n, factorbase)
    # Only the ones that divide n can divide what is left of it later. Most
    # numbers are not smooth, and that is known without the exponents.
    m = n
    for p in [p for p in factorbase if not n % p]:
        while m % p == 0:
            m = m // p
    if m != 1:
        return None
    return _discrete_log_exponents(n, factorbase)
