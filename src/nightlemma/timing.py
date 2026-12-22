"""Side-by-side timing. Old and new run in turn in one process, so noise hits both alike."""

from __future__ import annotations

import fcntl
import random
import statistics
import tempfile
from collections.abc import Iterator
from contextlib import contextmanager
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any

from .project import Runner

MIN_SPEEDUP = 1.10


@dataclass
class Timing:
    old_ms: float
    new_ms: float
    speedup: float
    low: float
    high: float
    rounds: int

    least: float = MIN_SPEEDUP

    @property
    def faster(self) -> bool:
        """Kept only when even the low end of the range is this much faster."""
        return self.low >= self.least

    def as_dict(self) -> dict[str, Any]:
        return {**{k: v for k, v in asdict(self).items() if k != "least"}, "faster": self.faster}


@contextmanager
def quiet() -> Iterator[None]:
    """One timing at a time on this machine."""
    with (Path(tempfile.gettempdir()) / "nightlemma-timing.lock").open("w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        yield


def summarise(samples: list[list[int]], draws: int = 2000) -> Timing:
    """The middle ratio of old to new, with a 95% bootstrap range."""
    ratios = [old / max(new, 1) for old, new in samples]
    rng = random.Random(0)
    middles = sorted(statistics.median(rng.choices(ratios, k=len(ratios))) for _ in range(draws))
    return Timing(
        old_ms=round(statistics.median(s[0] for s in samples) / 1e6, 5),
        new_ms=round(statistics.median(s[1] for s in samples) / 1e6, 5),
        speedup=round(statistics.median(ratios), 3),
        low=round(middles[int(draws * 0.025)], 3),
        high=round(middles[int(draws * 0.975)], 3),
        rounds=len(samples),
    )


def measure(runner: Runner, cases: list[list[Any]], rounds: int = 21, floor_ms: float = 15) -> Timing:
    with quiet():
        return summarise(runner.bench(cases, rounds, floor_ms))
