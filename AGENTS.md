# Instructions for coding agents

Night Lemma speeds up functions and keeps a rewrite only when Lean has checked a proof that it equals the original. Read `docs/DESIGN.md` first.

## Rules that will not change

- No proof, no change. Passing tests are never enough to accept a rewrite.
- A model may write rewrites and proofs. Only plain code and the two kernels may accept them.
- An adapter refuses what it can't translate exactly. When in doubt, raise `Unsupported` with a message that says what to write instead.
- Never skip, delete or weaken a test, and never exclude code from SonarQube, to make a check pass.
- Never write secrets to the repo, to logs or to prompts.
- Never edit files in `runs/` by hand. Never present a replayed run, or one by another model, as Tirion's.

## Layout

- `src/nightlemma/`: `adapters/` (source to shared form), `ir.py` (the shared form), `lean.py` (shared form to Lean), `gate.py`, `interp.py` and
  `conformance.py` (tests of the translation), `workers/` (run the real code), `timing.py`, `checks.py`, `job.py`, `proposer.py`, `result.py`, `cli.py`
- `lean/NightLemma/`: `Core.lean` (the core language), `Lemmas.lean` (facts any proof can use), `Exec.lean` (runnable floats, for tests only)
- `crew/`: the Omega workflows. `testbed/`: code to work on. `bench/`: the A/B test. `runs/`: logs of runs

## Commands

- Set up: `sh scripts/setup.sh`
- Test: `.venv/bin/python -m pytest --cov`
- After a change in `lean/`: `cd lean && lake build`
- A demo with no model: see "Run a night" in `README.md`

A change to the meaning of an operation touches four places: both adapters, `lean.py` or `Core.lean`, `interp.py`, and a test in `tests/test_translation.py`.

## Packages

Import from `@future-agi/omega-core`. Omega's own docs write `@omega/core`, which is its name inside their repository. Never install anything from
the `@omega` scope on npm. The PyPI package `lean4` has nothing to do with this project; don't install it.
