def latency_summary(durations: list[float]) -> tuple[float, float]:
    values = sorted(durations)
    last = len(durations) - 1
    if last <= 10:
        return values[-1], values[-1]
    return (
        values[round(last * 0.95)],
        values[round(last * 0.99)],
    )
