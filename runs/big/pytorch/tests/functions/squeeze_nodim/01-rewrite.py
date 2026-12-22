def squeeze_nodim(li: list[int]):
    out: list[int] = []
    for size in li:
        if size != 1:
            out.append(size)
    return out
