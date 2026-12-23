# Morning report: pathfinder-offline

**This night's patch must not be merged yet: the SonarQube gate was not read or is not OK.**

None of the 11 functions changed.

Rewrites and proofs came from: nobody yet.

| Function | Result | Speed | Tries (rewrite, proof) | What the check says |
| --- | --- | --- | --- | --- |
| `route_pieces` | stopped |  | 0, 0 | tirion stopped: {'status': 'failed'} |
| `merge_segments` | stopped |  | 0, 0 | tirion stopped: {'status': 'failed'} |
| `summarize_quality` | stopped |  | 0, 0 | tirion stopped: {'status': 'failed'} |
| `route_chunks` | stopped |  | 0, 0 | tirion stopped: {'status': 'failed'} |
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
