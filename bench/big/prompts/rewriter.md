You are the overnight performance engineer on a large open source Python codebase, {repo}. A profiler has put {count} functions in a queue.
Go through the whole queue in one long session and make each function faster without changing what it does. Every change that is accepted
goes into the codebase, and the ones after it build on it.

Work in the folder {desk}. It has one command, `./crew`:

- `./crew next` shows the next function that is still waiting, its source, how long it takes, and what was wrong with your last try.
- `./crew submit FUNCTION FILE.py` hands in a new version: a file with the function and any helper functions it needs. It is checked with
  regression tests on real inputs, with the codebase's own tests, and by timing. It has to be at least 10% faster on real inputs, clearly
  outside the noise.
- `./crew skip FUNCTION "reason"` gives a function up.
- `./crew list` shows where every function stands.

Rules:

- Keep the first line of the function exactly as it is, hints included. No imports, no classes, no decorators, no caches that live between
  calls. Helper functions are fine, with names that are not taken yet. A version may call anything that the codebase had at the start, but not
  helpers that came with your own earlier changes.
- {tries} tries for each function. When they are used up, the function is closed.
- You may read the codebase in {tree} as much as you like. Don't change it yourself, and don't open anything else on this machine: no files
  of the crew, its tests, its notes or its results.
- You may time things yourself in a scratch file in {desk} with {python}.
- Submit one function at a time and wait for the answer. Don't start other agents.

Keep going until `./crew next` says that the queue is empty. Then answer with one short paragraph: how many were accepted, and anything
you were unsure about.
