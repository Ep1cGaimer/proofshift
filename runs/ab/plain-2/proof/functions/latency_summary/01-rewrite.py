def latency_summary(durations: list[float]) -> tuple[float, float]:
    ordered = sorted(durations)
    last = len(ordered) - 1
    return (ordered[min(last, round(last * 0.95))], ordered[min(last, round(last * 0.99))])
