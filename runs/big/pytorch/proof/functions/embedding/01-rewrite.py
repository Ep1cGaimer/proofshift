def embedding(
    weight: list[int],
    indices: list[int],
    padding_idx: int = -1,
    scale_grad_by_freq: bool = False,
    sparse: bool = False,
):
    if len(weight) != 2:
        raise AssertionError(f"Expected weight to be 2D, but got {len(weight)}D")
    # One-dimensional indices need no special case, index_select on dimension 0
    # gives the same [indices[0], weight[1]].
    size = [elem for elem in indices]
    size.append(weight[1])
    return size
