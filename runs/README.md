# Runs

Files here are as the crew wrote them. They are never edited by hand.

- `ab/`: the raw A/B runs behind `bench/ab/RESULTS.md`. `results.json`, `tables.md` and `translation-fuzz.jsonl` were made from them by the scripts in `bench/`;
  `usage.json` was typed in from what the session tool reported.
- `first-tirion/`: the first run with Tirion as the model, on two functions, in under two minutes. It speeds up `latency_summary` and finds nothing faster for `score_by_road`.
- `plug-2026-12-23/`: pull the plug, with Tirion as the model. The crew was killed with `kill -9` at 11:07:05 UTC and started again ten seconds later; `events.jsonl` shows both
  processes. No finished step ran twice, and both functions ended up proven. The demo video shows this run.
- `night-2026-12-23/`: **the unattended run**, with Tirion as the model: 6 hours 5 minutes, from 11:08:49 to 17:14:25 UTC, 17 passes, 529 answers judged. Read `MORNING.md` first;
  `night.jsonl` has the time of every pass. 7 of the 11 functions got faster. Passes 7 to 11 got no answers because Tirion's usage limit was reached; the crew
  waited and tried again until answers came back. Nobody touched the run. The fixer below ran on the same computer in the last part of it, at the lowest priority.
- `debt-2026-12-23/`: the crew for SonarQube issues, on two real issues of this repository, with Tirion as the model. `events.jsonl` has every try and SonarQube's answer.
- `replay-2026-12-21/`: a full run through Omega with no model. It plays back the answers of `ab/careful-1` through the real checks. It was killed
  after 25 seconds on purpose and started again; `events.jsonl` shows both processes. **It is not an unattended six-hour run.**
- `fleet-2026-12-22/`: the ten C++ and Java functions through Omega, with no model. It plays back `bench/fleet/answers`, which Claude wrote while it built the adapters.
  `checks.json` and `translation-fuzz.jsonl` were made by the scripts in `bench/fleet/`.
- `pypdf/every-front/`: the change to pypdf's `bits2byte` behind `bench/pypdf/RESULTS.md`: every attempt, the patch, pypdf's test outcomes with it, the timings, the shapes nobody had seen, and the second check of the proof. **The files next to that folder belong to a first version that is
  no longer used**: it was slower on small pictures and needed more memory. Only `suite-start.json`, pypdf's test outcomes before any change, still counts.
- `fronts/`: the check on every front behind `bench/fronts/RESULTS.md`: every function against its own copy, every kept change, and the first pypdf patch.
- `big/`: the long runs on SymPy and PyTorch behind `bench/big/RESULTS.md`. `tests` is the side without proof and `proof` the side with it. `again` holds the 12 changes that were proven a second time after a mistake in the model was fixed. The files next to them hold what is readable, the chosen
  functions, the judge's verdicts, what the check for functions that something reads would refuse (`off-limits.json`, added after the run), the outcome of every test on every copy, and what PyTorch's shape analysis finds. In `conform-sympy.json`, two rows were run again alone after a timeout on a busy machine.
