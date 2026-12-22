def reduction_num_outputs(reduction_type: str) -> int:
    if reduction_type.startswith("welford"):
        return 3
    if reduction_type in (
        "argmax_with_value",
        "argmin_with_value",
        "online_softmax_reduce",
    ):
        return 2
    return 1
