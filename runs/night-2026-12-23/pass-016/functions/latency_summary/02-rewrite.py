def latency_summary(durations: list[float]) -> tuple[float, float]:
    values = sorted(durations)
    durations = len(durations) - 1
    nearest = round
    return (
        values[nearest(durations * 0.95)],
        values[nearest(durations * 0.99)],
    )
