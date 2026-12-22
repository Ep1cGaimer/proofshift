def _get_config(numels: dict[str, int]) -> dict[str, int]:
    """
    Convert numels ("x", "r0_", etc.) to block sizes ("XBLOCK", "R0_BLOCK"), etc.
    """
    cfg: dict[str, int] = {}
    for prefix, numel in numels.items():
        cfg[prefix.upper() + "BLOCK"] = numel
    return cfg
