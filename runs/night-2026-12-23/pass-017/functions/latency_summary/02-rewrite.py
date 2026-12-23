def latency_summary(durations: list[float]) -> tuple[float, float]:
    values = sorted(durations)
    last = len(durations) - 1
    durations = round
    return (
        values[durations(last * 0.95)],
        values[durations(last * 0.99)],
    )
