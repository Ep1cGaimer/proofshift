# The whole night

7 functions are faster than at the start of the night (proven, kept improvements).
Crew worked: 21935.6 seconds (first to last event in night.jsonl).
SonarQube: OK: may merge as far as the last analysis's gate is concerned; night.patch itself was not scanned.

## Needs you

| Item | Action or decision |
| --- | --- |
| Review night.patch | Read the patch and decide whether to merge; nothing was merged. |
| score_by_proximity | never got an answer in a stopped pass; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'} |
| score_by_road | never got an answer in a stopped pass; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'} |
| nearbyFeatures | never got an answer in a stopped pass; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'} |
| routeFeatures | never got an answer in a stopped pass; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'} |

## Faster now

Speedups below are separate measurements against each pass's input, not a combined speedup.

| Function | Pass improvements and proof |
| --- | --- |
| latency_summary | pass-001: 1.959x; proven (Lean kernel and nanoda); pass-013: 1.046x; proven (Lean kernel and nanoda) |
| match_roads | pass-003: 1.593x; proven (Lean kernel and nanoda); pass-012: 1.234x; proven (Lean kernel and nanoda); pass-013: 1.064x; proven (Lean kernel and nanoda); pass-015: 1.047x; proven (Lean kernel and nanoda) |
| merge_segments | pass-001: 1.071x; proven (Lean kernel and nanoda) |
| route_chunks | pass-002: 1.033x; proven (Lean kernel and nanoda) |
| route_pieces | pass-003: 1.02x; proven (Lean kernel and nanoda); pass-005: 1.061x; proven (Lean kernel and nanoda); pass-015: 1.086x; proven (Lean kernel and nanoda) |
| selectedBounds | pass-001: 1.227x; proven (Lean kernel and nanoda); pass-002: 1.381x; proven (Lean kernel and nanoda) |
| summarize_quality | pass-001: 1.467x; proven (Lean kernel and nanoda) |

## Tried and refused

| Function | Rewrites tried | Proofs tried | Most common refusal |
| --- | --- | --- | --- |
| nearbyFeatures | 44 | 0 | the rewrite was not measurably faster |
| routeFeatures | 44 | 0 | the rewrite was not measurably faster |
| score_by_proximity | 44 | 0 | the rewrite was not measurably faster |
| score_by_road | 44 | 0 | the rewrite was not measurably faster |

## What went wrong

| Time (UTC) | Event | Pass | Details |
| --- | --- | --- | --- |
| 2026-12-23T11:21:56.982000Z | waiting | — | pace |
| 2026-12-23T11:42:18.917000Z | waiting | — | pace |
| 2026-12-23T12:05:05.874000Z | waiting | — | pace |
| 2026-12-23T12:21:51.308000Z | waiting | — | pace |
| 2026-12-23T12:43:59.395000Z | waiting | — | pace |
| 2026-12-23T13:00:42.634000Z | waiting | — | pace |
| 2026-12-23T13:19:39.042000Z | waiting | — | no answers came: tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'} |
| 2026-12-23T13:45:07.315000Z | waiting | — | no answers came: tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'} |
| 2026-12-23T14:10:39.173000Z | waiting | — | no answers came: tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'} |
| 2026-12-23T14:36:19.401000Z | waiting | — | no answers came: tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'} |
| 2026-12-23T15:01:44.415000Z | waiting | — | no answers came: tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'}; tirion stopped: {'status': 'failed'} |
| 2026-12-23T15:29:58.771000Z | waiting | — | pace |
| 2026-12-23T15:48:47.395000Z | waiting | — | pace |
| 2026-12-23T16:09:47.786000Z | waiting | — | pace |
| 2026-12-23T16:33:01.395000Z | waiting | — | pace |
| 2026-12-23T16:50:25.836000Z | waiting | — | pace |

## Timeline

| Pass | Start (UTC) | End (UTC) | Kept |
| --- | --- | --- | --- |
| pass-001 | 2026-12-23T11:08:49.469000Z | 2026-12-23T11:21:54.532000Z | merge_segments, summarize_quality, latency_summary, selectedBounds |
| pass-002 | 2026-12-23T11:28:51.859000Z | 2026-12-23T11:42:18.762000Z | route_chunks, selectedBounds |
| pass-003 | 2026-12-23T11:48:54.157000Z | 2026-12-23T12:05:05.666000Z | route_pieces, match_roads |
| pass-004 | 2026-12-23T12:08:56.586000Z | 2026-12-23T12:21:51.157000Z | nothing |
| pass-005 | 2026-12-23T12:29:01.543000Z | 2026-12-23T12:43:59.227000Z | route_pieces |
| pass-006 | 2026-12-23T12:49:03.938000Z | 2026-12-23T13:00:42.449000Z | nothing |
| pass-007 | 2026-12-23T13:09:06.254000Z | 2026-12-23T13:19:38.815000Z | nothing |
| pass-008 | 2026-12-23T13:34:38.964000Z | 2026-12-23T13:45:07.104000Z | nothing |
| pass-009 | 2026-12-23T14:00:07.263000Z | 2026-12-23T14:10:38.982000Z | nothing |
| pass-010 | 2026-12-23T14:25:43.408000Z | 2026-12-23T14:36:19.243000Z | nothing |
| pass-011 | 2026-12-23T14:51:20.741000Z | 2026-12-23T15:01:44.252000Z | nothing |
| pass-012 | 2026-12-23T15:16:46.757000Z | 2026-12-23T15:29:58.507000Z | match_roads |
| pass-013 | 2026-12-23T15:36:49.038000Z | 2026-12-23T15:48:47.139000Z | latency_summary, match_roads |
| pass-014 | 2026-12-23T15:56:51.221000Z | 2026-12-23T16:09:47.552000Z | nothing |
| pass-015 | 2026-12-23T16:16:54.027000Z | 2026-12-23T16:33:00.123000Z | route_pieces, match_roads |
| pass-016 | 2026-12-23T16:36:59.451000Z | 2026-12-23T16:50:25.592000Z | nothing |
| pass-017 | 2026-12-23T16:56:59.454000Z | 2026-12-23T17:14:23.478000Z | nothing |

| Gate evidence | Recorded message |
| --- | --- |
| pass-017 | quality gate OK on the last analysis of Ep1cGaimer_proofshift |
