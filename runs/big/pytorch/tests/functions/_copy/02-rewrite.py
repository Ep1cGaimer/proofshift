def _copy(self: list[int]):
    # This makes a new list even when ``self`` already is one, because
    # callers change the result in place (see for example ``unsqueeze``
    # and ``slice``).
    return list(self)
