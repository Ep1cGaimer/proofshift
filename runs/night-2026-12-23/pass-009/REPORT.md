# Morning report: pathfinder-offline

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

SonarQube: quality gate OK on the last analysis of Ep1cGaimer_proofshift.

Gate: OK. This gate is for the last analysis of the main branch, not for the patch.

87 open issues; showing up to ten from the last analysis, not the patch.

| Rule | Severity | File | Line | Message | Changed function |
| --- | --- | --- | --- | --- | --- |
| jssecurity:S8707 | MAJOR | crew/debt.mjs | 21 | Path Traversal via faulty LLM-supplied CLI arguments | not in a changed function |
| jssecurity:S8707 | MAJOR | crew/debt.mjs | 29 | Path Traversal via faulty LLM-supplied CLI arguments | not in a changed function |
| jssecurity:S8707 | MAJOR | crew/debt.mjs | 60 | Path Traversal via faulty LLM-supplied CLI arguments | not in a changed function |
| jssecurity:S8689 | CRITICAL | crew/debt.mjs | 61 | Sensitive Data Disclosure via logs | not in a changed function |
| jssecurity:S8701 | MAJOR | crew/debt.mjs | 66 | Command Injection via faulty LLM-supplied CLI arguments | not in a changed function |
| jssecurity:S8705 | MAJOR | crew/debt.mjs | 66 | Command Argument Injection via faulty LLM-supplied CLI arguments | not in a changed function |
| jssecurity:S8707 | MAJOR | crew/debt.mjs | 67 | Path Traversal via faulty LLM-supplied CLI arguments | not in a changed function |
| jssecurity:S8707 | MAJOR | crew/debt.mjs | 110 | Path Traversal via faulty LLM-supplied CLI arguments | not in a changed function |
| jssecurity:S8707 | MAJOR | crew/debt.mjs | 115 | Path Traversal via faulty LLM-supplied CLI arguments | not in a changed function |
| pythonsecurity:S8707 | MAJOR | src/nightlemma/debt.py | 31 | Path Traversal via faulty LLM-supplied CLI arguments in debt.Crew() | not in a changed function |

Function matches use the original source lines from the last analysis; the sample is not a complete issue list.

## What a proof here covers

- The Lean statement says the new function gives the same result or the same kind of error for every input, and every behaviour of the outside functions.
- It rests on the translation from source to Lean, which is tested against the real code, not proven.
- It does not cover running time, memory, the text of error messages, or inputs that break the type hints.
