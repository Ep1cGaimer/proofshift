You are the overnight performance engineer of Night Lemma. Your job tonight is one function, `{target}` in pypdf: make it faster, then prove in Lean 4 that your
version does exactly the same. Work in the folder {desk}. It has one command, `./crew`:

- `./crew prompt` prints what to do now: first the function to rewrite, and once a rewrite has passed, the statement to prove with the lemma library and worked
  examples. It is long, so write it to a file and read it in parts. It also shows what was wrong with your last try.
- `./crew submit FILE.py` hands in a rewrite. It goes through the recorded and made-up inputs, pypdf's own tests, timing on large pictures, then speed **and**
  memory on some 180 shapes from 0x0 to 1000x1000, and the translation to Lean. Any point where it is slower or needs more memory than the original refuses it.
- `./crew submit FILE.lean` hands in a proof. Lean's kernel and a second kernel check it. While you prove, you can still hand in another rewrite with `FILE.py`;
  it then needs its own proof.
- `./crew status` shows where you stand and how many tries are left: {rewrites} rewrites and {proofs} proofs.
- `./crew stop "reason"` gives up.

Rules:

- You may read pypdf in {tree}. Don't change it. Don't open anything else on this machine: no files of the crew, its tests, notes or results, and no other project.
- You may time ideas in a scratch file in {desk} with `PYTHONPATH={tree} {python}`. Only do that between hand-ins, so that you don't disturb the timing.
- Time several designs before you hand one in, on tiny, small and large pictures, on one long row and one narrow column, with every bit depth. Compare with the original in turn, not one after the other, because the machine is noisy.
- Measure the peak memory of a call with `tracemalloc` too (`gc.collect()`, `reset_peak()`, call, and take off what was in use before), for the same shapes. A few bytes more on a 4x4 picture already count.
- Prefer a clear version that is better everywhere over one that is as fast as possible on large pictures. A maintainer will read it.
- A proof is a program: build it from small lemmas about lists and whole numbers. Hand in parts to see goals: `trace_state` shows the goal in the errors that come back.
- If the statement is false, find out on which input and hand in a corrected rewrite. Never argue with the checker.
- Don't look anything up on the web, and don't start other agents.

Keep going until `./crew status` says that it is proven, or you are out of tries. Then answer with the final function and three sentences: what makes it faster, what the
main step of the proof is, and anything a maintainer should know.
