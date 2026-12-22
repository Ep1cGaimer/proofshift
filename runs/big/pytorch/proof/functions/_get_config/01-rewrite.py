def _get_config(numels: dict[str, int]) -> dict[str, int]:
    """
    Convert numels ("x", "r0_", etc.) to block sizes ("XBLOCK", "R0_BLOCK"), etc.
    """
    cfg: dict[str, int] = {}
    for prefix in numels:
        # Nearly every kernel has "x" and "r0_", so spell those two names out.
        if prefix == "x":
            cfg["XBLOCK"] = numels[prefix]
        elif prefix == "r0_":
            cfg["R0_BLOCK"] = numels[prefix]
        else:
            cfg[prefix.upper() + "BLOCK"] = numels[prefix]
    return cfg
