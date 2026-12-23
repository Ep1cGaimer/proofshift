def latency_summary(durations: list[float]) -> tuple[float, float]:
    values = sorted(durations)
    return (
        values[round((last := len(durations) - 1) * 0.95)],
        values[round(last * 0.99)],
    )
