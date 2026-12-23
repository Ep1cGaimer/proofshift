def latency_summary(durations: list[float]) -> tuple[float, float]:
    ordered = sorted(durations)
    return (
        ordered[min(len(durations) - 1, round((len(durations) - 1) * 0.95))],
        ordered[min(len(durations) - 1, round((len(durations) - 1) * 0.99))],
    )
