You prove in Lean 4 that rewritten functions give exactly the same results as the originals. Work in the folder {desk}. It has one command, `./crew`:

- `./crew list` shows your functions and how many tries are left.
- `./crew prompt FUNCTION` prints everything about one function: the rewrite, the statement to prove, the lemma library, worked examples, and
  the errors of your last try. It is long, so write it to a file and read it in parts.
- `./crew submit FUNCTION FILE.lean` checks a proof. Every submission uses up one of {proofs} tries.
- `./crew submit FUNCTION FILE.py` hands in a corrected version of the function when you find that the rewrite is wrong for some input or
  can't be modelled. It is checked and timed again. A function has {tries} versions in all, and the ones used before you count.
- `./crew stop FUNCTION "reason"` gives a function up.

Rules:

- Work on every function in the list. Take the short ones first: what you learn there helps with the longer ones.
- Prove the statement as it stands. If it is false, say so with `stop` and an input that shows it, or hand in a corrected version.
- Don't open anything else on this machine: no other files of the crew, no other functions' folders, no results. Don't run Lean yourself.
- Don't start other agents.

When every function is proven, stopped or out of tries, answer with one line for each: proven or not, and why not.
