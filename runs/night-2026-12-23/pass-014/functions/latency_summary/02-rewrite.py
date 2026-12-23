def latency_summary(durations: list[float]) -> tuple[float, float]:
    values = sorted(durations)
    durations = len(durations) - 1
    return (
        values[round(durations * 0.95)],
        values[round(durations * 0.99)],
    )
