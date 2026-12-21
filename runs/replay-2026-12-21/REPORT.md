# Morning report: pathfinder-offline

10 of 11 functions are faster. The changes are in `night.patch`; nothing was merged.

Rewrites and proofs came from: replay.

| Function | Result | Speed | Tries (rewrite, proof) | What the check says |
| --- | --- | --- | --- | --- |
| `route_pieces` | proven | 1.15x (1.14 to 1.16) | 3, 1 | Lean kernel and nanoda agree; axioms: propext, Classical.choice, Quot.sound |
| `merge_segments` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: timing, 0.99 times as fast (95% range 0.97 to 1.00); the low end must reach 1.10 |
| `summarize_quality` | proven | 1.21x (1.20 to 1.22) | 1, 1 | Lean kernel and nanoda agree; axioms: propext, Classical.choice, Quot.sound |
| `route_chunks` | proven | 1.18x (1.14 to 1.18) | 4, 1 | Lean kernel and nanoda agree; axioms: propext, Classical.choice, Quot.sound |
| `latency_summary` | proven | 1.89x (1.67 to 2.04) | 1, 1 | Lean kernel and nanoda agree; axioms: propext, Classical.choice, Quot.sound |
| `score_by_proximity` | proven | 1.44x (1.43 to 1.45) | 3, 1 | Lean kernel and nanoda agree; axioms: propext, Classical.choice, Quot.sound |
| `score_by_road` | proven | 17.54x (16.19 to 17.64) | 1, 4 | Lean kernel and nanoda agree; axioms: propext, Quot.sound |
| `match_roads` | proven | 2.20x (2.19 to 2.23) | 2, 1 | Lean kernel and nanoda agree; axioms: propext, Classical.choice, Quot.sound |
| `nearbyFeatures` | proven | 1.41x (1.38 to 1.49) | 2, 3 | Lean kernel and nanoda agree; axioms: propext, Classical.choice, Quot.sound |
| `routeFeatures` | proven | 2.08x (2.01 to 2.12) | 3, 1 | Lean kernel and nanoda agree; axioms: propext, Classical.choice, Quot.sound |
| `selectedBounds` | proven | 2.91x (2.88 to 3.05) | 1, 2 | Lean kernel and nanoda agree; axioms: propext, Classical.choice, Quot.sound |

## Checks on the final code

All regression tests pass with every kept change applied.

SonarQube: not connected, no SONAR_TOKEN was set, so no gate was read.

## What a proof here covers

- The Lean statement says the new function gives the same result or the same kind of error for every input, and every behaviour of the outside functions.
- It rests on the translation from source to Lean, which is tested against the real code, not proven.
- It does not cover running time, memory, the text of error messages, or inputs that break the type hints.
