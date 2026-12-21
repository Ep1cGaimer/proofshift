# Instructions for coding agents

Proofshift speeds up slow Python functions overnight and keeps a rewrite only when it is proven equivalent to the original.

## Status

The architecture is still being settled. Do not start on the checker or the crew until `docs/DESIGN.md` exists.

## Rules that will not change

- No proof, no pull request. Passing tests are never enough to accept a rewrite.
- An AI may propose rewrites and proofs. Only plain code and the solver may accept them.
- Never skip, delete or weaken a test, and never exclude code from SonarQube, to make a check pass.
- Never write secrets to the repo, to logs or to prompts.
- Never edit files in `runs/` by hand.

## Layout

- `src/proofshift/`: Python package. Tests are in `tests/`.
- `crew/`: TypeScript agents that run on Omega. Needs Node.js 22.18 or later.
- `runs/`: logs of unattended runs.

## Commands

- Install: `python -m pip install -e ".[dev]"`
- Test: `python -m pytest --cov`

## Omega packages

Import from `@future-agi/omega-core`. Omega's own docs write `@omega/core`, which is its name inside their repository. Never install anything from the `@omega` scope on npm.
