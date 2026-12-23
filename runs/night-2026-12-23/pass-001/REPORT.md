# Morning report: pathfinder-offline

**This night's patch must not be merged yet: the SonarQube gate was not read or is not OK.**

4 of 11 functions are faster. The changes are in `night.patch`; nothing was merged.

Rewrites and proofs came from: tirion.

| Function | Result | Speed | Tries (rewrite, proof) | What the check says |
| --- | --- | --- | --- | --- |
| `route_pieces` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: translation, line 42: expected float, got str [f'{second[0]:.6f},{second[1]:.6f}'] |
| `merge_segments` | proven | 1.07x (1.05 to 1.08) | 4, 3 | Lean kernel and nanoda agree; axioms: propext, Classical.choice, Quot.sound |
| `summarize_quality` | proven | 1.47x (1.41 to 1.49) | 2, 3 | Lean kernel and nanoda agree; axioms: propext, Classical.choice, Quot.sound |
| `route_chunks` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: timing, 1.00 times as fast (95% range 0.87 to 1.06); the low end must reach 1.01 |
| `latency_summary` | proven | 1.96x (1.87 to 2.06) | 1, 2 | Lean kernel and nanoda agree; axioms: propext, Classical.choice, Quot.sound |
| `score_by_proximity` | not proven |  | 4, 0 | no rewrite attempts left |
| `score_by_road` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: timing, 1.00 times as fast (95% range 0.99 to 1.03); the low end must reach 1.01 |
| `match_roads` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: timing, 0.96 times as fast (95% range 0.91 to 0.98); the low end must reach 1.01 |
| `nearbyFeatures` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: translation, line 36: changing part of a value in place is not supported; build a new one [point[0] = point[1]] |
| `routeFeatures` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: timing, 1.06 times as fast (95% range 1.00 to 1.11); the low end must reach 1.01 |
| `selectedBounds` | proven | 1.23x (1.06 to 1.32) | 4, 1 | Lean kernel and nanoda agree; axioms: propext, Classical.choice |

## Checks on the final code

All regression tests pass with every kept change applied.

## SonarQube

SonarQube: no gate was read: project is unknown or private (HTTP 404).

0 open issues; showing up to ten from the last analysis, not the patch.

| Rule | Severity | File | Line | Message | Changed function |
| --- | --- | --- | --- | --- | --- |

Function matches use the original source lines from the last analysis; the sample is not a complete issue list.

## What a proof here covers

- The Lean statement says the new function gives the same result or the same kind of error for every input, and every behaviour of the outside functions.
- It rests on the translation from source to Lean, which is tested against the real code, not proven.
- It does not cover running time, memory, the text of error messages, or inputs that break the type hints.
