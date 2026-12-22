def expand(self: list[int], sizes: list[int]):
    lead = len(sizes) - len(self)
    if lead < 0:
        raise AssertionError(
            f"Expected len(sizes) ({len(sizes)}) >= len(self) ({len(self)})"
        )

    out: list[int] = []
    for i, targetSize in enumerate(sizes):
        # dimensions that self does not have count as 1
        size = self[i - lead] if i >= lead else 1
        if targetSize == -1:
            # -1 keeps the size
            if i < lead:
                raise AssertionError(
                    f"Expected dim ({i - lead}) >= 0 when targetSize is -1"
                )
        elif size != targetSize:
            if size != 1:
                raise AssertionError(
                    f"Expected size ({size}) == 1 when size != targetSize ({targetSize})"
                )
            size = targetSize
        # exactly one append for each dimension, and no early exit from the
        # loop, so that symbolic shape analysis can unroll it
        out.append(size)
    return out
