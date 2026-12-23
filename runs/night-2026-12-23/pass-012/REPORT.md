# Morning report: pathfinder-offline

1 of 11 functions are faster. The changes are in `night.patch`; nothing was merged.

Rewrites and proofs came from: tirion.

| Function | Result | Speed | Tries (rewrite, proof) | What the check says |
| --- | --- | --- | --- | --- |
| `route_pieces` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: fronts, MORE MEMORY at 15 of 16 tested inputs. A call may not need more at its peak than before, at any size. The worst: |
| `merge_segments` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: timing, 1.01 times as fast (95% range 0.97 to 1.04); the low end must reach 1.01 |
| `summarize_quality` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: fronts, MORE MEMORY at 1 of 32 tested inputs. A call may not need more at its peak than before, at any size. The worst: |
| `route_chunks` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: timing, 0.98 times as fast (95% range 0.96 to 1.01); the low end must reach 1.01 |
| `latency_summary` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: timing, 1.03 times as fast (95% range 1.00 to 1.04); the low end must reach 1.01 |
| `score_by_proximity` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: timing, 1.02 times as fast (95% range 0.99 to 1.04); the low end must reach 1.01 |
| `score_by_road` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: timing, 1.00 times as fast (95% range 0.98 to 1.04); the low end must reach 1.01 |
| `match_roads` | proven | 1.23x (1.19 to 1.29) | 4, 2 | Lean kernel and nanoda agree; axioms: propext, Classical.choice, Quot.sound |
| `nearbyFeatures` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: timing, 0.96 times as fast (95% range 0.90 to 1.07); the low end must reach 1.01 |
| `routeFeatures` | not proven |  | 4, 0 | no rewrite attempts left |
| `selectedBounds` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: timing, 0.91 times as fast (95% range 0.88 to 0.93); the low end must reach 1.01 |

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
