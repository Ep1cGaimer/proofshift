# Morning report: fleet

10 of 10 functions are faster. The changes are in `night.patch`; nothing was merged.

Rewrites and proofs came from: replay.

| Function | Result | Speed | Tries (rewrite, proof) | What the check says |
| --- | --- | --- | --- | --- |
| `depot_for_orders` | proven | 2.54x (2.33 to 2.73) | 1, 1 | Lean kernel and nanoda agree; axioms: propext, Classical.choice, Quot.sound |
| `moving_load` | proven | 9.49x (9.36 to 9.55) | 1, 1 | Lean kernel and nanoda agree; axioms: propext, Classical.choice, Quot.sound |
| `waits_at_ranks` | proven | 10.15x (10.07 to 10.54) | 1, 1 | Lean kernel and nanoda agree; axioms: propext, Classical.choice, Quot.sound |
| `route_costs` | proven | 1052.29x (1046.45 to 1068.08) | 1, 1 | Lean kernel and nanoda agree; axioms: propext |
| `prefix_checksums` | proven | 158.37x (156.85 to 158.93) | 1, 1 | Lean kernel and nanoda agree; axioms: propext, Classical.choice, Quot.sound |
| `totalsByRoad` | proven | 30.19x (29.38 to 30.90) | 1, 1 | Lean kernel and nanoda agree; axioms: propext, Classical.choice, Quot.sound |
| `movingLoad` | proven | 2.45x (2.29 to 2.51) | 1, 1 | Lean kernel and nanoda agree; axioms: propext, Classical.choice, Quot.sound |
| `waitsAtRanks` | proven | 13.60x (12.80 to 13.96) | 1, 1 | Lean kernel and nanoda agree; axioms: propext, Classical.choice, Quot.sound |
| `chargeLevels` | proven | 179.64x (178.27 to 181.65) | 1, 1 | Lean kernel and nanoda agree; axioms: propext, Classical.choice, Quot.sound |
| `firstVisits` | proven | 19.24x (18.89 to 19.49) | 1, 1 | Lean kernel and nanoda agree; axioms: propext, Classical.choice, Quot.sound |

## Checks on the final code

All regression tests pass with every kept change applied.

SonarQube: not connected, no SONAR_TOKEN was set, so no gate was read.

## What a proof here covers

- The Lean statement says the new function gives the same result or the same kind of error for every input, and every behaviour of the outside functions.
- C++: where the old function has undefined behaviour, such as a signed overflow, the new one may do anything. Where it has none, the new one has none.
- Java: whole numbers wrap around as they do in Java, and lists have at most 2147483647 items.
- It rests on the translation from source to Lean, which is tested against the real code, not proven.
- It does not cover running time, memory, the text of error messages, or inputs that break the type hints.
