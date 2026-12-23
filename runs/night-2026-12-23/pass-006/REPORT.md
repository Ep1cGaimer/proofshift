# Morning report: pathfinder-offline

**This night's patch must not be merged yet: the SonarQube gate was not read or is not OK.**

None of the 11 functions changed.

Rewrites and proofs came from: tirion.

| Function | Result | Speed | Tries (rewrite, proof) | What the check says |
| --- | --- | --- | --- | --- |
| `route_pieces` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: timing, 1.01 times as fast (95% range 0.97 to 1.05); the low end must reach 1.01 |
| `merge_segments` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: timing, 1.02 times as fast (95% range 0.99 to 1.08); the low end must reach 1.01 |
| `summarize_quality` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: timing, 0.98 times as fast (95% range 0.97 to 1.02); the low end must reach 1.01 |
| `route_chunks` | stopped |  | 3, 0 | tirion stopped: {'status': 'failed'}; last refusal: timing, 1.02 times as fast (95% range 1.00 to 1.03); the low end must reach 1.01 |
| `latency_summary` | stopped |  | 0, 0 | tirion stopped: {'status': 'failed'} |
| `score_by_proximity` | stopped |  | 0, 0 | tirion stopped: {'status': 'failed'} |
| `score_by_road` | stopped |  | 0, 0 | tirion stopped: {'status': 'failed'} |
| `match_roads` | stopped |  | 0, 0 | tirion stopped: {'status': 'failed'} |
| `nearbyFeatures` | stopped |  | 0, 0 | tirion stopped: {'status': 'failed'} |
| `routeFeatures` | stopped |  | 0, 0 | tirion stopped: {'status': 'failed'} |
| `selectedBounds` | stopped |  | 0, 0 | tirion stopped: {'status': 'failed'} |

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
