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
  `conformance.py` (tests of the translation), `workers/` (run the real code; Java's is `adapters/java/Worker.java`), `timing.py`, `checks.py`, `job.py`, `proposer.py`, `result.py`, `morning.py` (whole-night report and patch), `cli.py`
- `adapters/`: `python.py` and `typescript.mjs` stand alone. `cpp.py` and `java/Tree.java` both feed `typed.py`
- `lean/NightLemma/`: `Core.lean` (the core language), `Machine.lean` (fixed-size integers for C++ and Java), `Lemmas.lean` and `MachineLemmas.lean` (facts any proof can use),
  `Exec.lean` (runnable floats, for tests only)
- `crew/`: the Omega workflows, `all-night.mjs` (consecutive passes), `debt.mjs` (SonarQube issue fixes checked by tests and the PR gate), and `watch.mjs` (readable live journals). `testbed/`: code to work on (`fleet` is invented). `bench/`: the A/B test, and the C++ and Java checks in `fleet/`. `runs/`: logs of runs

## Commands

- Set up: `sh scripts/setup.sh`
- Test: `.venv/bin/python -m pytest --cov`
- After a change in `lean/`: `cd lean && lake build`
- A demo with no model: see "Run a night" in `README.md`

A change to the meaning of an operation touches four places: the adapters, `lean.py` or a file in `lean/`, `interp.py`, and a test in `tests/test_translation.py` or `tests/test_compiled.py`.
After a change in an adapter for C++ or Java, also run `.venv/bin/python bench/fleet/fuzz.py 100`.

## Packages

Import from `@future-agi/omega-core`. Omega's own docs write `@omega/core`, which is its name inside their repository. Never install anything from
the `@omega` scope on npm. The PyPI package `lean4` has nothing to do with this project; don't install it.
