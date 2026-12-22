# C++ and Java: what was tried and what came out

PathFinder has no C++ and no Java, so nothing here is about PathFinder, and the [A/B test](../ab/RESULTS.md) stays as it was. The ten
functions are invented and slow on purpose ([testbed/fleet](../../testbed/fleet/README.md)). **The speedups show that the tool works on
these languages, not what real code would gain.**

## Rewrite, timing and proof

Run through the Omega crew on December 22, 2026; the logs are in `runs/fleet-2026-12-22/`.

| Function | Language | What changed | Speed (95% range) | Result |
| --- | --- | --- | --- | --- |
| `depot_for_orders` | C++ | a search for each order became a map | 2.54x (2.33 to 2.73) | proven |
| `moving_load` | C++ | a window added up again became a sliding sum | 9.49x (9.36 to 9.55) | proven, without a new overflow |
| `waits_at_ranks` | C++ | sort once | 10.15x (10.07 to 10.54) | proven |
| `route_costs` | C++ | a sum that never changes moved out of the loop | 1052x (1046 to 1068) | proven |
| `prefix_checksums` | C++ | a running checksum | 158x (157 to 159) | proven |
| `totalsByRoad` | Java | a scan for each road became a map | 30.2x (29.4 to 30.9) | proven |
| `movingLoad` | Java | a window added up again became a sliding sum | 2.45x (2.29 to 2.51) | proven, with numbers that wrap around |
| `waitsAtRanks` | Java | sort once | 13.6x (12.8 to 14.0) | proven |
| `chargeLevels` | Java | a running level | 180x (178 to 182) | proven |
| `firstVisits` | Java | a search among earlier stops became a map | 19.2x (18.9 to 19.5) | proven |

**This says nothing about how often a model succeeds.** Claude (Anthropic) wrote the rewrites and the proofs in the same session that built
the adapters, saw Lean's errors as often as it liked, and added the general lemmas it needed to `MachineLemmas.lean`. The run in `runs/` plays the
finished answers back through the real checks. No other model has been tried on C++ or Java.

## Wrong rewrites

Ten rewrites with a planted mistake are in `planted/`. The regression tests let eight of them pass. None was accepted: the proof of the right
version fails on every one, and for each of the ten Lean accepts a proof that its statement is *false* (`refute.lean`), so an accepted
proof can't exist.

The one that shows why C++ needs more than Java is `moving_load-adds-first`. It adds the new stop before it takes the old one off. In Java that is
fine, because the sum wraps around and back. In C++ `[2147483647, 0, 1]` with a window of 2 overflows on the way, which is undefined
behaviour, although every window's own total fits.

## Do the adapters tell the truth?

- 35 C++ and 32 Java sample functions, one for each feature: compiled code, the shared form and Lean agree on random inputs that include the
  largest and smallest numbers, NaN and infinity (`tests/test_compiled.py`). NaN is left out where C++ sorts, since the compiler can't show that undefined case.
- 200 random programs, 100 for each language, on 300 inputs each: 0 differences in 60,000 runs, of which 24,394 ended in an exception or undefined
  behaviour (`fuzz.py`, `runs/fleet-2026-12-22/translation-fuzz.jsonl`).
- The ten accepted rewrites against their originals, compiled, on 3,000 more inputs each: 0 differences (`check.py`, `checks.json`).

These are tests, not proofs. A mistake in an adapter is still the most likely way for a wrong rewrite to get through.

## Do it again

```sh
node crew/night.mjs runs/fleet --python .venv/bin/python --project testbed/fleet --proposer replay:bench/fleet/answers
.venv/bin/python bench/fleet/check.py
.venv/bin/python bench/fleet/fuzz.py 100
```
