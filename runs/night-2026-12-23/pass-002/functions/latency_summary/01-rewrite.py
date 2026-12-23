def latency_summary(durations: list[float]) -> tuple[float, float]:
    values = sorted(durations)
    return (
        values[round((len(durations) - 1) * 0.95)],
        values[round((len(durations) - 1) * 0.99)],
    )
