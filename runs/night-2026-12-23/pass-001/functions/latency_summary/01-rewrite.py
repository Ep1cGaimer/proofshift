def latency_summary(durations: list[float]) -> tuple[float, float]:
    values = sorted(durations)
    return (
        values[min(len(durations) - 1, round((len(durations) - 1) * 0.95))],
        values[min(len(durations) - 1, round((len(durations) - 1) * 0.99))],
    )
