# Morning report: pathfinder-offline

**This night's patch must not be merged yet: the SonarQube gate was not read or is not OK.**

2 of 11 functions are faster. The changes are in `night.patch`; nothing was merged.

Rewrites and proofs came from: tirion.

| Function | Result | Speed | Tries (rewrite, proof) | What the check says |
| --- | --- | --- | --- | --- |
| `route_pieces` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: translation, line 52: can't combine str and str [canonical_second < canonical_first] |
| `merge_segments` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: fronts, SLOWER at 1 of 32 tested inputs. A change may not be slower at any size. The worst: |
| `summarize_quality` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: timing, 1.01 times as fast (95% range 0.99 to 1.04); the low end must reach 1.01 |
| `route_chunks` | proven | 1.03x (1.02 to 1.05) | 2, 3 | Lean kernel and nanoda agree; axioms: propext, Classical.choice, Quot.sound |
| `latency_summary` | not proven |  | 4, 0 | no rewrite attempts left; last refusal: timing, 1.01 times as fast (95% range 0.98 to 1.03); the low end must reach 1.01 |
| `score_by_proximity` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: translation, line 39: expected tuple[float, float], got float [math.hypot((center[0] - distance[0]) * 111320, (center[1] - distance[1 |
| `score_by_road` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: form, syntax error in the rewrite: invalid character '’' (U+2019) (<unknown>, line 1) |
| `match_roads` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: timing, 0.95 times as fast (95% range 0.94 to 0.96); the low end must reach 1.01 |
| `nearbyFeatures` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: translation, line 40: changing part of a value in place is not supported; build a new one [point[0] = point[1]] |
| `routeFeatures` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: translation, line 40: this statement is not supported; use =, +=, ++, push or Map.set on a local variable [segments.forEach((segment) |
| `selectedBounds` | proven | 1.38x (1.33 to 1.42) | 2, 5 | Lean kernel and nanoda agree; axioms: propext, Classical.choice, Quot.sound |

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
