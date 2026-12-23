def latency_summary(durations: list[float]) -> tuple[float, float]:
    values = sorted(durations)
    last = len(durations) - 1
    return (
        values[min(last, round(last * 0.95))],
        values[min(last, round(last * 0.99))],
    )
