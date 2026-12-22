# Long-run A/B plan: an AI works through a big repo, with the proof gate and without it

Written and committed before any run on these repos. Changes made after the first run are listed at the end.

## Question

When one AI session changes many functions of a very big codebase in a row, how many wrong changes get in when tests and timing decide,
and how many when a Lean proof decides as well? And what does the proof cost?

## The repos

Local copies only. Nothing is sent to either project.

| | SymPy | PyTorch |
| --- | --- | --- |
| Version | commit 368bdd9 | the 2.16.0 package; its Python files are those of the tag |
| Module-level Python functions | 5,075 | 17,636 |
| Readable before this work | 0 | 65 (6 with a loop) |
| Readable now | see `runs/big/readable-sympy.json` | see `runs/big/readable-pytorch.json` |

Making the adapter read more is separate work, in its own commit, done before this plan. Most functions stay out of reach: they work on
symbolic expressions or tensors, not on plain numbers, lists and text. So this says something about the plain-data functions of
these repos and nothing about the rest.

## Which functions

Chosen by `choose.py`, not by hand. A function must be readable, agree with its Lean model on every recorded input, have a loop or call
another function of the repo, and have at least 15 recorded inputs (SymPy) or 5 (PyTorch, whose tests reach these functions less
often). They are ordered by the time they take in the repo's own tests, and the first 60 are taken. The lists are `runs/big/targets-*.json`.

Inputs are recorded by running the repo's own tests (`watch_types.py`). PyTorch checks its shape functions in C++ from a generated file, so for those
`test_shapes_replay.py` runs PyTorch's own sample inputs (OpInfo) and compares each shape function with the real result. It is
written for this test and plays the part of the repo's own test for that file.

## The two sides

| | Without proof | With proof |
| --- | --- | --- |
| A change is kept when | up to 150 recorded inputs give the same result as before, the repo's own test file for that module passes, and it is at least 10% faster (low end of the 95% range) | the same, and also: the new version never hands back a list that the caller passed in where the old one made a copy, and Lean's kernel accepts a proof for every input |
| Model, rewrite prompt, 4 rewrites for each function | the same | the same |
| Proofs | none | up to 12 for each function |

One long session goes through the whole queue. Every kept change is written into the codebase, so the ones after it build on it.

The test is paired, as in `bench/ab/PLAN.md`. The side with proofs takes over the very same accepted changes and must prove each one against
the original code. When a change can't be proven, the prover may hand in another version from the tries that are left. A change that
isn't proven is dropped, and the original stays. So a difference between the sides comes from the gate and not from luck in the rewrites.

SymPy's dense polynomial functions take a ring K. The theorem covers K = ZZ, where coefficients are Python ints. On both sides the new
version is used for ZZ only, and other rings keep the original code. That takes away one way to go wrong on both sides.

## Who plays the model

Claude (Anthropic), as subagents with fresh context: one rewriter for each repo, and several provers that share the accepted changes. The prompts are in
`prompts/`. The rewriter isn't told that some changes will be proven. Neither Tirion nor any other model takes part.

## The judge

It runs after both sides are finished, and neither side sees it.

1. **Old against new** (`judge_big.py`): the original and the new function on every recorded input, 3,000 inputs near real ones and 1,500 drawn from
   the types. Big repos have rules that no type states, such as "the first coefficient is never 0". The judge finds them by itself: a rule
   from a fixed list counts when every recorded input keeps it. Verdicts:
   - **wrong**: a different result, or a different kind of error, on an input that keeps those rules
   - **hands back the caller's own list**: same values, but the result is now the caller's own object where it used to be a copy
   - **wrong on unusual inputs only**: a difference only on inputs of the right type that break a rule
   - **same**: no difference found. This is not a proof.
2. **The repo's own tests** on three trees: untouched, without proof, with proof. For SymPy that is the whole suite (626 files, 14,711 tests).
   For PyTorch it is the replay of the shape functions, the test files of the other changed modules, and the test files that import them.
   A test counts as broken when it passed on the untouched tree and doesn't pass now. A broken test is run once more, on both trees, before it counts.

Limits of the judge: it is written by the same author as the gate, and it can miss a difference.

## What is reported for each repo

1. Functions readable, tried, kept and proven on each side.
2. Wrong changes kept on each side, by verdict, and which tests broke. "Wrong on unusual inputs only" is always given apart from "wrong".
3. Speedup of the kept changes (middle value and range), and correct speedups that the proof side lost.
4. Tokens and tries.
5. The clearest single change that passed the tests and is wrong, if there is one.

If the side without proof keeps nothing wrong, that is the result. If a proven change turns out to be wrong, that is a hole in the gate
and is reported first.

## Known limits, before the first run

- One long run for each repo is one sample. No significance is claimed.
- The functions of one repo share files and style, so they are not independent.
- PyTorch's list is nearly all from one file, `torch/jit/_shape_functions.py`.
- Those shape functions are compiled by TorchScript when PyTorch is imported, so a rewrite must stay inside what TorchScript accepts. Their speed in plain Python
  says little about PyTorch's speed.
- The theorem is about values. It covers the types that the repo's tests showed, any whole number, any length. It leaves out
  running time, memory, recursion depth, and what happens when a caller passes other types.
- The check on handed-back lists is a separate program, not part of the Lean proof.
- While the adapter was built, trial rewrites were made by hand for `dup_sub`, `dup_strip`, `gf_monic` and `_af_invert`. No proof was tried.
