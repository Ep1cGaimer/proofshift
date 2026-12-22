def broadcast(a: list[int], b: list[int]):
    lead = len(a) - len(b)
    expandedSizes: list[int] = []
    if lead >= 0:
        for i, sizeA in enumerate(a):
            sizeB = b[i - lead] if i >= lead else 1
            if sizeA != sizeB and sizeA != 1 and sizeB != 1:
                # TODO: only assertion error is bound in C++ compilation right now
                raise AssertionError(
                    f"The size of tensor a {sizeA} must match the size of tensor b ({sizeB}) at non-singleton dimension {i}"
                )
            expandedSizes.append(sizeB if sizeA == 1 else sizeA)
    else:
        for i, sizeB in enumerate(b):
            sizeA = a[i + lead] if i + lead >= 0 else 1
            if sizeA != sizeB and sizeA != 1 and sizeB != 1:
                raise AssertionError(
                    f"The size of tensor a {sizeA} must match the size of tensor b ({sizeB}) at non-singleton dimension {i}"
                )
            expandedSizes.append(sizeB if sizeA == 1 else sizeA)

    return expandedSizes
