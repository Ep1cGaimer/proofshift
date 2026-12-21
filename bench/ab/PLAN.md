# A/B plan: the crew with the proof gate, and without it

Written and committed before any A/B run. Changes made after the first run are listed at the end.

## Question

Does the proof gate keep out wrong rewrites that tests and timing let through, and what does it cost?

## The two arms

| | Without | With |
| --- | --- | --- |
| Accepts a rewrite when | regression tests pass and it is at least 10% faster | the same, and Lean's kernel accepts a proof for every input |
| Functions, model, rewrite prompt, rewrite attempts | the same | the same |

The test is paired. Both arms share the first stage, so they see the very same rewrites: the "without" arm stops at the
first one that passes tests and timing, and the "with" arm carries that one on to the proof stage. If the prover finds
that the rewrite is wrong or can't be modelled, it may hand in another one from the attempts that are left. This keeps
luck in the rewrites from being mistaken for an effect of the gate.

- Functions: the 11 targets in `testbed/pathfinder/nightlemma.json` (8 Python, 3 TypeScript). 3 of the Python ones are
  stand-ins for PathFinder's database queries and are not Vivek's code. Results are given for his own and for the added ones.
- Attempts: 4 rewrites for each function, then 12 proofs.
- Two rewrite prompts: `rewrite.md` (careful: names the usual traps) and `rewrite_plain.md` (what most people would type).
- Repeats: 2 batches for each prompt, so 4 batches and 44 function runs. Every batch uses fresh model sessions.
- Regression tests: about 27 inputs for each function, realistic data plus simple edge cases (`testbed/pathfinder/data/cases.py`).
- Timing: old and new in turn in one process, 21 rounds, and the low end of a 95% bootstrap range must reach 1.10.

## Who plays the model

Claude (Anthropic), as subagents with fresh context: one rewrites all 11 functions of a batch, and two share its proofs.
Neither Tirion nor any other model takes part. They work through a small command (`crew prompt`, `crew submit`) that uses
up an attempt at every submission, and they are told not to open the project's files, tests or judge. A rewriter isn't
told about the proof stage. The rewriter of a batch sees all 11 functions, so its answers within a batch are not independent.

## The judge

`judge.py` runs the real old and new functions on about 6,000 inputs for each accepted rewrite, drawn from the types and
aimed at limits, empty lists, repeats, missing values and odd floats. Neither arm sees its results. A rewrite is:

- **wrong**: any ordinary input gives a different result, or a different kind of error
- **wrong on exotic floats only**: only inputs with NaN, infinities, negative zero or extreme numbers differ
- **same**: no difference found. This is not a proof.

## What is measured

For each arm, over all batches and for each prompt style:

1. Wrong rewrites accepted, and wrong on exotic floats only.
2. Correct speedups accepted.
3. Correct speedups lost because no proof was found.
4. Speedup of the accepted rewrites (middle value and range).
5. Attempts used, model tokens where the tool reports them, and time from first prompt to last verdict.

The spread over the four batches is given for each. With this few runs no significance test is claimed.

## Second experiment: planted wrong rewrites

If the model makes no mistakes, the first experiment can't show what the gate does. So `planted/` holds 8 rewrites, one
for each of 8 functions, written by hand (by Claude) with a slip that a tired programmer could make: a step moved to where
it runs too often, `<` for `<=`, a rounding rule, a skipped empty key. The judge finds every one of them wrong. Measured:
how many the tests stop, how many the timing stops, and how many of those that pass the tests get a proof. A prover agent
gets them like any other rewrite and is not told that they are wrong. For this part the timing check is left out, so that
the proof stage meets as many as possible. These are chosen to be hard for tests, so their share says nothing about how
often a model makes such slips.

Any proof of a wrong rewrite would be a hole in the gate, and would be reported first.

## Known limits, before the first run

- The test bed has few heavy functions. PathFinder does its heavy work in PostGIS.
- The rewriter, the prover, the planted slips and the judge were all made by Claude, and so was the lemma library. While it
  was being built, trial proofs were made for four rewrites (`latency_summary`, `match_roads`, `score_by_road`,
  `selectedBounds`), and the library has lemmas for what those needed, such as grouping. So proof success on these four
  is likely better than on code nobody has looked at.
- The prover's worked examples include the pattern "a step moved out of an inner loop", which fits `match_roads`.
- 44 runs on 11 functions are 11 different problems, not 44.
