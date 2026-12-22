def stride_order2fill_order(order: Sequence[int | Integer]) -> Sequence[int]:
    """
    Convert stride order to fill order
    For channel last format,

    stride order = [3, 0, 2, 1] and fill order = [1, 3, 2, 0]
    """
    lookup: dict[int, int] = {}
    idx = 0
    for pos in order:
        lookup[pos] = idx
        idx += 1
    return [lookup[i] for i in range(idx)]
