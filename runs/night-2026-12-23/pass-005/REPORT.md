# Morning report: pathfinder-offline

**This night's patch must not be merged yet: the SonarQube gate was not read or is not OK.**

1 of 11 functions are faster. The changes are in `night.patch`; nothing was merged.

Rewrites and proofs came from: tirion.

| Function | Result | Speed | Tries (rewrite, proof) | What the check says |
| --- | --- | --- | --- | --- |
| `route_pieces` | proven | 1.06x (1.02 to 1.08) | 2, 8 | Lean kernel and nanoda agree; axioms: propext, Classical.choice, Quot.sound |
| `merge_segments` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: fronts, SLOWER at 1 of 32 tested inputs. A change may not be slower at any size. The worst: |
| `summarize_quality` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: timing, 1.00 times as fast (95% range 0.98 to 1.04); the low end must reach 1.01 |
| `route_chunks` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: translation, line 144: !r, !s and !a are not supported [f'{longitude!s} {latitude!s}'] |
| `latency_summary` | not proven |  | 4, 0 | no rewrite attempts left; last refusal: timing, 1.02 times as fast (95% range 0.99 to 1.05); the low end must reach 1.01 |
| `score_by_proximity` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: fronts, MORE MEMORY at 31 of 33 tested inputs. A call may not need more at its peak than before, at any size. The worst: |
| `score_by_road` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: timing, 1.02 times as fast (95% range 1.00 to 1.02); the low end must reach 1.01 |
| `match_roads` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: form, syntax error in the rewrite: invalid character '’' (U+2019) (<unknown>, line 1) |
| `nearbyFeatures` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: translation, line 48: changing part of a value in place is not supported; build a new one [point[0] = point[1]] |
| `routeFeatures` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: fronts, MORE MEMORY at 22 of 25 tested inputs. A call may not need more at its peak than before, at any size. The worst: |
| `selectedBounds` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: timing, 0.99 times as fast (95% range 0.98 to 1.03); the low end must reach 1.01 |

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
