"""Adds up runs/fronts/every.json: what survives, and what stops the rest."""

from __future__ import annotations

import json
import statistics
from collections import Counter
from pathlib import Path
from typing import Any

FILE = Path(__file__).resolve().parents[2] / "runs" / "fronts" / "every.json"


def reasons(row: dict[str, Any]) -> list[str]:
    fronts = {"slower somewhere": row["slower"], "more memory somewhere": row["hungrier"], "something stays in memory": bool(row.get("stays")) or row["lasting"][1] > row["lasting"][0], "not faster overall": not row["faster overall"], "its code is read": row["read by something"]}
    return [k for k, v in fronts.items() if v]


def main() -> None:
    rows = json.loads(FILE.read_text())
    groups: dict[str, dict[str, Any]] = {}
    for name, row in rows.items():
        groups.setdefault(name.split("/")[0].split()[0], {})[name] = row
    for group, found in groups.items():
        kept = {n: r for n, r in found.items() if not reasons(r)}
        print(f"\n{group}: {len(kept)} of {len(found)} survive; {sum(r['tested'] for r in found.values())} inputs tested")
        print("  stopped by", dict(Counter(" and ".join(reasons(r)) for r in found.values() if reasons(r))))
        print("  any of", dict(Counter(w for r in found.values() for w in reasons(r))))
        if kept:
            speeds = [r["overall"]["speedup"] for r in kept.values()]
            print(f"  speed on the larger inputs: middle {statistics.median(speeds):.2f}, {min(speeds):.2f} to {max(speeds):.2f}")
            for n, r in kept.items():
                gains = [1 / p["ratio"] for p in r["points"]]
                print(f"    {n}: {r['overall']['speedup']:.2f} times on larger inputs; at the points {min(gains):.2f} to {max(gains):.2f}")
        near = [n for n, r in found.items() if r["slower"] and reasons(r) == ["slower somewhere"] and all(p["what"].startswith("K=QQ") for p in r["points"] if p["slower"])]
        print("  stopped only by the extra test that other number domains now go through:", len(near), near)
        empty = [n for n, r in found.items() if reasons(r) == ["slower somewhere"] and n not in near and max(min(p["ns"]) for p in r["points"] if p["slower"]) < 1000]
        print("  slower only on calls that take less than a microsecond:", len(empty), empty)
        few = [n for n, r in found.items() if reasons(r) == ["more memory somewhere"] and max(p["bytes"][1] - p["bytes"][0] for p in r["points"]) <= 64]
        print("  stopped only by at most 64 bytes more:", len(few), few)


if __name__ == "__main__":
    main()
