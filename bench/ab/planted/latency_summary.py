def latency_summary(durations: list[float]) -> tuple[float, float]:
    ordered = sorted(durations)
    last = len(durations) - 1
    return (ordered[min(last, int(last * 0.95 + 0.5))], ordered[min(last, int(last * 0.99 + 0.5))])
