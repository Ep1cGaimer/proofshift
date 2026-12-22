def _format_runtime_wrapper_sources(sources: Sequence[tuple[str, str]]) -> str:
    return "\n\n".join([f"# {name}\n{source}" for name, source in sources])
