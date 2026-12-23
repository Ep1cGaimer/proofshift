# Morning report: pathfinder-offline

None of the 11 functions changed.

Rewrites and proofs came from: tirion.

| Function | Result | Speed | Tries (rewrite, proof) | What the check says |
| --- | --- | --- | --- | --- |
| `route_pieces` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: timing, 1.04 times as fast (95% range 0.91 to 1.10); the low end must reach 1.01 |
| `merge_segments` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: translation, line 90: can't index unknown [merged[-1][0]] |
| `summarize_quality` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: fronts, MORE MEMORY at 1 of 32 tested inputs. A call may not need more at its peak than before, at any size. The worst: |
| `route_chunks` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: timing, 1.03 times as fast (95% range 0.99 to 1.09); the low end must reach 1.01 |
| `latency_summary` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: form, the rewrite must define latency_summary exactly once |
| `score_by_proximity` | not proven |  | 4, 0 | no rewrite attempts left |
| `score_by_road` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: timing, 0.99 times as fast (95% range 0.94 to 1.03); the low end must reach 1.01 |
| `match_roads` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: timing, 0.99 times as fast (95% range 0.96 to 1.02); the low end must reach 1.01 |
| `nearbyFeatures` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: timing, 0.98 times as fast (95% range 0.96 to 1.01); the low end must reach 1.01 |
| `routeFeatures` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: fronts, MORE MEMORY at 22 of 25 tested inputs. A call may not need more at its peak than before, at any size. The worst: |
| `selectedBounds` | no faster rewrite |  | 4, 0 | the rewrite attempts ran out; last refusal: timing, 0.91 times as fast (95% range 0.81 to 0.97); the low end must reach 1.01 |

## Checks on the final code

All regression tests pass with every kept change applied.

## SonarQube

SonarQube: quality gate OK on the last analysis of Ep1cGaimer_proofshift.

Gate: OK. This gate is for the last analysis of the main branch, not for the patch.

86 open issues; showing up to ten from the last analysis, not the patch.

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
