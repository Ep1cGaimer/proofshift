def _check_pair(minterm1, minterm2):
    """
    Checks if a pair of minterms differs by only one bit. If yes, returns
    index, else returns `-1`.
    """
    x = 0
    terms = iter(minterm1)
    for i in terms:
        if i != minterm2[x]:
            index = x
            for i in terms:
                x += 1
                if i != minterm2[x]:
                    return -1
            return index
        x += 1
    return -1
