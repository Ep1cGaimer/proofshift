def _all_elements_same(values: list[Any]) -> bool:
    if not values:
        return True
    first_value = values[0]
    # An explicit loop keeps the exact ``==`` semantics (NaN, SymInt, objects
    # with their own ``__eq__``), which ``list.count`` or a set would not.
    for value in values:
        if value == first_value:
            continue
        return False
    return True
