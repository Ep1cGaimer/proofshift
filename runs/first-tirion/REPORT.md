# Morning report: pathfinder-offline

1 of 2 functions are faster. The changes are in `night.patch`; nothing was merged.

Rewrites and proofs came from: tirion.

| Function | Result | Speed | Tries (rewrite, proof) | What the check says |
| --- | --- | --- | --- | --- |
| `latency_summary` | proven | 1.95x (1.93 to 2.04) | 1, 2 | Lean kernel and nanoda agree; axioms: propext, Classical.choice, Quot.sound |
| `score_by_road` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: timing, 1.01 times as fast (95% range 1.00 to 1.02); the low end must reach 1.01 |

## Checks on the final code

All regression tests pass with every kept change applied.

SonarQube: not connected, no SONAR_TOKEN was set, so no gate was read.

## What a proof here covers

- The Lean statement says the new function gives the same result or the same kind of error for every input, and every behaviour of the outside functions.
- It rests on the translation from source to Lean, which is tested against the real code, not proven.
- It does not cover running time, memory, the text of error messages, or inputs that break the type hints.
