"""The numbers of the long run, from the files it left behind: results.py REPO"""

import json
import statistics
import sys
from collections import Counter
from pathlib import Path

RUNS = Path(__file__).resolve().parents[2] / "runs" / "big"


def main(which: str) -> None:
    judge = json.loads((RUNS / which / "judge.json").read_text())
    states = {side: {p.parent.name: json.loads(p.read_text()) for p in sorted((RUNS / which / side / "functions").glob("*/state.json"))} for side in ("tests", "proof")}
    kept = {}
    for side, all_of in states.items():
        good = {n: s for n, s in all_of.items() if s["outcome"] in ("accepted without proof", "proven")}
        kept[side] = good
        speeds = {n: s["attempts"][s["rewrite"] - 1]["timing"]["speedup"] for n, s in good.items()}
        tries = Counter(a["kind"] for s in all_of.values() for a in s["attempts"])
        print(f"\n{which}, {'without proof' if side == 'tests' else 'with proof'}: {len(all_of)} functions, kept {len(good)}, verdicts {dict(Counter(judge[f'{side}/{n}']['verdict'] for n in good))}")
        print(f"  speedup: middle {statistics.median(speeds.values()):.2f}, {min(speeds.values()):.2f} to {max(speeds.values()):.2f}; tries {dict(tries)}; best {sorted(speeds.items(), key=lambda p: -p[1])[:5]}")
        print("  not kept:", {n: f"{s['outcome']}: {s.get('why', '')[:90]}" for n, s in all_of.items() if n not in good and (side == "tests" or n in kept["tests"])})
        for n in good:
            v = judge[f"{side}/{n}"]
            if v["verdict"] != "same":
                print("  !", n, v["verdict"], {k: (v[k]["different"], v[k]["shares"], v[k]["cases"]) for k in ("recorded", "fits", "unusual") if k in v}, (v.get("fits") or {}).get("first") or (v.get("unusual") or {}).get("first") or v.get("first"))
    both = [n for n in kept["proof"] if n in kept["tests"]]
    same_text = [n for n in both if states["proof"][n]["rewrite"] == states["tests"][n]["rewrite"]]
    print(f"\nproven as first written: {len(same_text)}; proven in another version: {len(both) - len(same_text)}")
    ratio = [states["proof"][n]["attempts"][states["proof"][n]["rewrite"] - 1]["timing"]["speedup"] / states["tests"][n]["attempts"][states["tests"][n]["rewrite"] - 1]["timing"]["speedup"] for n in both if n not in same_text]
    if ratio:
        print(f"speed of those against the unproven version: middle {statistics.median(ratio):.2f}, {min(ratio):.2f} to {max(ratio):.2f}")
    firsts = Counter(sum(a["kind"] == "proof" for a in s["attempts"]) for s in kept["proof"].values())
    print("proofs needed:", dict(sorted(firsts.items())), "second kernel:", Counter(str(a.get("second_kernel")) for s in kept["proof"].values() for a in s["attempts"] if a["kind"] == "proof" and a["ok"]))


if __name__ == "__main__":
    main(sys.argv[1])
