def _check_pair(minterm1, minterm2):
    """
    Checks if a pair of minterms differs by only one bit. If yes, returns
    index, else returns `-1`.
    """
    # Early termination seems to be faster than list comprehension,
    # at least for large examples.
    index = -1
    x = 0
    for i in minterm1:  # counting is faster than enumerate or zip
        if i != minterm2[x]:
            if index != -1:
                return -1
            index = x
        x += 1
    return index
