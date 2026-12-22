def _remove_duplication_in_list(orig_list: list[str]) -> list[str]:
    # a dictionary keeps the first of equal keys and their order
    return list({item: True for item in orig_list})
