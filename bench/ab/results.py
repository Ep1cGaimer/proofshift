"""Turns the raw A/B runs into the tables in RESULTS.md. Writes tables.md and results.json."""

from __future__ import annotations

import json
import math
import statistics
from pathlib import Path
from typing import Any

RUNS = Path(__file__).resolve().parents[2] / "runs" / "ab"
BATCHES = ["careful-1", "careful-2", "plain-1", "plain-2"]
KEPT = ("proven", "accepted without proof")


def load() -> list[dict[str, Any]]:
    rows = []
    for batch in BATCHES:
        judged = json.loads((RUNS / batch / "judge.json").read_text())
        for arm in ("tests", "proof"):
            for file in sorted((RUNS / batch / arm / "functions").glob("*/state.json")):
                s = json.loads(file.read_text())
                kept = s["outcome"] in KEPT
                rows.append(
                    {
                        "batch": batch, "arm": arm, "target": s["target"], "origin": s["origin"], "outcome": s["outcome"], "kept": kept,
                        "rewrites": sum(a["kind"] == "rewrite" for a in s["attempts"]), "proofs": sum(a["kind"] == "proof" for a in s["attempts"]),
                        "speedup": s["attempts"][s["rewrite"] - 1]["timing"]["speedup"] if kept else None,
                        "verdict": judged.get(f"{arm}/{s['target']}", {}).get("verdict") if kept else None,
                    }
                )  # fmt: skip
    return rows


def middle(rows: list[dict[str, Any]]) -> float:
    return statistics.median(r["speedup"] for r in rows if r["kept"])


def main() -> None:
    rows = load()
    usage = json.loads((RUNS / "usage.json").read_text())
    out = ["| Batch | Arm | Kept | Same | Wrong | Exotic only | Middle speedup | Rewrites tried | Proofs tried | Model tokens |", "| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |"]
    pick = lambda **want: [r for r in rows if all(r[k] == v for k, v in want.items())]  # noqa: E731
    label = {"tests": "without proof", "proof": "with proof"}
    total: dict[str, dict[str, Any]] = {}
    for arm in ("tests", "proof"):
        for batch in BATCHES:
            some = pick(batch=batch, arm=arm)
            count = lambda v, some=some: sum(r["verdict"] == v for r in some)  # noqa: E731
            u = usage[batch]
            tokens = u["rewriter"]["tokens"] + (sum(v["tokens"] for k, v in u.items() if k != "rewriter") if arm == "proof" else 0)
            row = {"kept": sum(r["kept"] for r in some), "same": count("same"), "wrong": count("wrong"), "exotic": count("wrong on exotic floats only"),
                   "rewrites": sum(r["rewrites"] for r in some), "proofs": sum(r["proofs"] for r in some), "tokens": tokens}  # fmt: skip
            t = total.setdefault(arm, dict.fromkeys(row, 0))
            for k, v in row.items():
                t[k] += v
            out.append(f"| {batch} | {label[arm]} | {row['kept']} of {len(some)} | {row['same']} | {row['wrong']} | {row['exotic']} | {middle(some):.2f}x | {row['rewrites']} | {row['proofs']} | {tokens:,} |")
        t = total[arm]
        out.append(f"| **all** | **{label[arm]}** | **{t['kept']} of 44** | **{t['same']}** | **{t['wrong']}** | **{t['exotic']}** | **{middle(pick(arm=arm)):.2f}x** | **{t['rewrites']}** | **{t['proofs']}** | **{t['tokens']:,}** |")
    out += ["", "| Function | Whose | Without proof | With proof | Kept with proof | Proofs tried |", "| --- | --- | --- | --- | --- | --- |"]
    targets = sorted({r["target"] for r in rows}, key=lambda t: (pick(target=t)[0]["origin"] != "pathfinder", t))
    show = lambda some: ", ".join(f"{r['speedup']:.2f}x" + {"same": "", "wrong": " (wrong)"}.get(r["verdict"], " (exotic)") if r["kept"] else "none" for r in some)  # noqa: E731
    ratios = []
    for t in targets:
        a, b = pick(target=t, arm="tests"), pick(target=t, arm="proof")
        ratios += [y["speedup"] / x["speedup"] for x, y in zip(a, b, strict=True) if x["kept"] and y["kept"]]
        out.append(f"| `{t}` | {'PathFinder' if a[0]['origin'] == 'pathfinder' else 'added'} | {show(a)} | {show(b)} | {sum(r['kept'] for r in b)} of 4 | {', '.join(str(r['proofs']) for r in b)} |")
    lost = [r for r in pick(arm="tests", verdict="same") if not pick(arm="proof", batch=r["batch"], target=r["target"])[0]["kept"]]
    first = [r for r in pick(arm="proof") if r["proofs"] == 1 and r["outcome"] == "proven"]
    result = {
        "arms": total,
        "lost_correct": [f"{r['batch']} {r['target']}" for r in lost],
        "proven_at_first_proof": len(first),
        "speed_kept_by_proof_arm": round(math.exp(statistics.mean(math.log(r) for r in ratios)), 3),
        "same_or_faster_with_proof": sum(r >= 0.98 for r in ratios), "pairs": len(ratios),
        "middle_speedup": {arm: {o: round(middle(pick(arm=arm, origin=o)), 2) for o in ("pathfinder", "added")} for arm in ("tests", "proof")},
        "planted": json.loads((RUNS / "planted" / "funnel.json").read_text()),
        "rows": rows,
    }  # fmt: skip
    (RUNS / "tables.md").write_text("\n".join(out) + "\n")
    (RUNS / "results.json").write_text(json.dumps(result, indent=1) + "\n")
    print("\n".join(out))
    print({k: v for k, v in result.items() if k not in ("rows", "planted")})


if __name__ == "__main__":
    main()
