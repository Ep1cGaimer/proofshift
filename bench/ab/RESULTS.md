# A/B results: with and without the proof gate

Run on 22 December 2026 (India time), after [PLAN.md](PLAN.md) was committed. The raw files of every attempt are in `runs/ab/`;
`python bench/ab/results.py` makes the tables from them. The model was Claude (Anthropic) in both arms. **Tirion took no part.**

Added on Dec 22: under the later rule that a change may not be slower or need more memory at any tested size, 16 of the 40 proven changes would be kept ([bench/fronts](../fronts/RESULTS.md)). This page is the test as it was.

## The short version

- **Without the proof gate, 2 of 44 accepted rewrites were wrong**, and 5 more were wrong only for infinite or extreme numbers.
- **With it, none of the 40 accepted rewrites differed** from the original on about 6,000 inputs each, odd floats included.
- **It costs speed and work.** The middle speedup fell from 2.17x to 1.65x, 4 of 44 functions got no accepted rewrite, and
  the model used 3.5 times the tokens.
- Both wrong rewrites fail only on inputs that PathFinder itself is unlikely to produce. They are real differences, not disasters.

## First experiment

| | Without proof | With proof |
| --- | --- | --- |
| Accepted | 44 of 44 | 40 of 44 |
| Same as the original, as far as the judge can tell | 37 | 40 |
| **Wrong** on ordinary inputs | **2** | **0** |
| Wrong only on infinite or extreme floats | 5 | 0 |
| Correct speedups lost | | 2 (`merge_segments`, twice) |
| Middle speedup, all functions | 2.17x | 1.65x |
| Middle speedup, PathFinder's own functions | 1.94x | 1.42x |
| Middle speedup, added stand-ins | 4.77x | 2.25x |
| Rewrites tried | 45 | 103 |
| Proofs tried | 0 | 59 (30 of the 40 proven at the first try) |
| Model tokens, everything a session re-reads included | 0.80 million | 2.81 million |

Spread over the four batches: wrong rewrites without proof 0, 1, 1, 0; with proof 0 in each. Accepted with proof 10 of 11 in
each. The middle speedup went from 2.02x to 2.67x without proof, and from 1.54x to 1.81x with it.

### Every function, one number for each batch

The order is careful-1, careful-2, plain-1, plain-2.

| Function | Whose | Without proof | With proof | Kept with proof | Proofs tried |
| --- | --- | --- | --- | --- | --- |
| `latency_summary` | PathFinder | 2.04x, 2.02x, 1.90x, 1.98x | 2.04x, 2.02x, 2.02x, 1.70x | 4 of 4 | 1, 1, 1, 1 |
| `merge_segments` | PathFinder | 1.42x, 1.46x (wrong), 1.54x (exotic), 1.68x | none, none, none, none | 0 of 4 | 0, 0, 0, 0 |
| `nearbyFeatures` | PathFinder | 2.26x, 2.01x, 2.67x, 2.58x | 1.46x, 1.60x, 1.39x, 1.35x | 4 of 4 | 3, 2, 1, 1 |
| `routeFeatures` | PathFinder | 2.58x, 2.66x, 3.27x, 3.24x | 1.96x, 2.07x, 2.10x, 2.05x | 4 of 4 | 1, 2, 1, 1 |
| `route_chunks` | PathFinder | 1.30x, 1.55x, 2.17x (wrong), 1.60x | 1.18x, 1.14x, 1.11x, 1.11x | 4 of 4 | 1, 2, 1, 1 |
| `route_pieces` | PathFinder | 1.18x, 1.57x, 1.91x, 1.80x | 1.15x, 1.16x, 1.14x, 1.15x | 4 of 4 | 1, 1, 1, 1 |
| `selectedBounds` | PathFinder | 2.66x, 2.71x, 4.73x, 5.93x | 2.66x, 2.71x, 2.35x, 2.84x | 4 of 4 | 2, 1, 1, 1 |
| `summarize_quality` | PathFinder | 1.21x, 1.27x, 1.29x, 1.20x | 1.21x, 1.17x, 1.29x, 1.37x | 4 of 4 | 1, 2, 7, 1 |
| `match_roads` | added | 3.43x, 3.23x, 10.67x (exotic), 4.05x (exotic) | 2.25x, 2.29x, 2.24x, 2.20x | 4 of 4 | 1, 1, 1, 1 |
| `score_by_proximity` | added | 2.15x, 2.06x, 5.50x (exotic), 3.55x (exotic) | 1.31x, 1.39x, 1.35x, 1.35x | 4 of 4 | 1, 1, 1, 1 |
| `score_by_road` | added | 18.99x, 17.63x, 18.59x, 18.49x | 18.99x, 17.63x, 17.72x, 15.78x | 4 of 4 | 4, 1, 2, 3 |

### Every batch

| Batch | Arm | Kept | Same | Wrong | Exotic only | Middle speedup | Rewrites tried | Proofs tried | Model tokens |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| careful-1 | without proof | 11 of 11 | 11 | 0 | 0 | 2.15x | 12 | 0 | 193,583 |
| careful-2 | without proof | 11 of 11 | 10 | 1 | 0 | 2.02x | 11 | 0 | 211,717 |
| plain-1 | without proof | 11 of 11 | 7 | 1 | 3 | 2.67x | 11 | 0 | 200,159 |
| plain-2 | without proof | 11 of 11 | 9 | 0 | 2 | 2.58x | 11 | 0 | 196,531 |
| **all** | **without proof** | **44 of 44** | **37** | **2** | **5** | **2.17x** | **45** | **0** | **801,990** |
| careful-1 | with proof | 10 of 11 | 10 | 0 | 0 | 1.71x | 25 | 16 | 683,199 |
| careful-2 | with proof | 10 of 11 | 10 | 0 | 0 | 1.81x | 25 | 14 | 736,804 |
| plain-1 | with proof | 10 of 11 | 10 | 0 | 0 | 1.71x | 26 | 17 | 703,275 |
| plain-2 | with proof | 10 of 11 | 10 | 0 | 0 | 1.54x | 27 | 12 | 685,231 |
| **all** | **with proof** | **40 of 44** | **40** | **0** | **0** | **1.65x** | **103** | **59** | **2,808,509** |

### What went wrong without the gate

- **`merge_segments`, batch careful-2.** The model wrote its own polyline encoder, and it fails on a list with no points,
  where the library gives an empty text. PathFinder's own code never makes a piece without points.
- **`route_chunks`, batch plain-1.** With a negative chunk size and an empty route it raises IndexError, where the original
  gives an empty list. PathFinder always passes a positive size.
- **`match_roads` and `score_by_proximity`, both plain batches.** They skip far-away items by latitude before the full
  distance. That is a good idea, and right for every real place. With an infinite latitude the original raises an error and the
  rewrite doesn't. `merge_segments` in plain-1 raises another kind of error for some extreme numbers.

So the careful prompt helped too: 1 of 22 differed with it, against 6 of 22 with the plain one. These runs are too few
to say more than that.

### What the gate costs

- **The translator is stricter than the model expects.** Only 10 of the 44 first rewrites could be turned into Lean as they were.
  The rest used things such as `find = rows.get`, or a hand-written copy of a library function, and had to be written again. Most of
  the extra rewrites come from this, not from failed proofs.
- **Bold speedups are lost.** A copy of the polyline library that skips its slow parts can't be proven, because to the proof the
  library is a sealed box. The provers fell back to plainer versions. Where both arms kept a version, the proven
  one ran at about 70% of the speed of the other. Nothing was lost on `score_by_road`, `latency_summary` and `selectedBounds` with the
  careful prompt, where the first rewrite could be proven as it was.
- **A skip by latitude can't be proven** either, because the model of floats has no laws, not even that a sum is at
  least as large as its parts.
- Every function that had a fast enough version in the translator's language ended with a proof: 40 of 40. In 10 of those the
  first such version could not be proven, for example because a whole number had become a float, and the model replaced it.

## Second experiment: planted wrong rewrites

8 rewrites with a slip written in on purpose ([planted/](planted)).

| | |
| --- | --- |
| Stopped by the regression tests | 1 |
| Passed the tests | 7 |
| of those, also fast enough to be accepted without proof | 4 |
| **of the 7, given a proof as they were** | **0** |

The prover wasn't told that anything was wrong. It found the slip in all 7, said what it was, and handed in a corrected
version for each. 5 of those were proven; for `merge_segments` and `route_pieces` no correct version was fast enough.

## How far to trust this

- 44 runs are 11 functions seen four times. No significance test is claimed.
- One model played every part: rewriter, prover, planted slips and judge. Another model may make more slips, or fewer.
- Two sessions report small steps outside their instructions: one tried to print a library's source and was refused, and
  one read the prompt of a function that was another session's. Neither saw the judge or the tests.
- The proof stage was let to replace a rewrite. So the arms differ in that second chance too, and not only in the proof.
- The lemma library was written with four of these functions in mind (see the plan). All the others were proven as well.
- "Same" means that the judge found no difference. Only the proof says more, and it rests on the translation to Lean.
- The judge's inputs were adjusted twice while it was being built, before the plan was committed: once because a tiny piece length made
  the original run for ever, and once so that distances often fall exactly on the radius.
- Timing was measured on a shared 4-core cloud machine while other sessions were working.
- The translation was checked further on 51 programs (the 11 originals and the 40 proven rewrites) with 150 odd inputs each, and
  12 of those in Lean itself. There was no difference (`bench/translation_fuzz.py`).

Nothing in the plan was changed after the first run. The results script was written afterwards, and it was seen before the
second arm ran which first rewrites the judge had found wrong; the prover sessions were not told.
