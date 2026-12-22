def _remove_duplication_in_list(orig_list: list[str]) -> list[str]:
    return list(dict.fromkeys(orig_list))
