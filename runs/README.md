# Runs

Files here are as the crew wrote them. They are never edited by hand.

- `ab/`: the raw A/B runs behind `bench/ab/RESULTS.md`. `results.json`, `tables.md` and `translation-fuzz.jsonl` were made from them by the scripts in `bench/`;
  `usage.json` was typed in from what the session tool reported.
- `replay-2026-12-21/`: a full run through Omega with no model. It plays back the answers of `ab/careful-1` through the real checks. It was killed
  after 25 seconds on purpose and started again; `events.jsonl` shows both processes. **It is not an unattended six-hour run.**
