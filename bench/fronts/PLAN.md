# No compromises: the rule, written down before any run

Until now a rewrite was kept when it was proven the same and at least 10% faster on larger inputs. That lets a trade through: the pypdf change is 50 times as fast on big pictures, nearly four times as slow on 8x8 ones, and
needs more memory. The new rule is that a kept change is better or equal on every front.

A change is refused when it fails **any** of these:

| Front | Rule | How sure |
| --- | --- | --- |
| Same results | Lean's kernel accepts the theorem, for every input of the types | proven |
| Faster overall | on the larger inputs, the low end of the 95% range of the speedup is above the noise limit | measured |
| Never slower | at no point of the grid below is the new version slower beyond the noise limit | measured |
| No more memory | at no point of the grid does a call need more memory at its peak; nothing stays allocated between calls that didn't before | measured |
| Nothing else breaks | the project's own tests pass, and nothing reads the function's code (`readers.py`) | tested |

Speed and memory are measured on the points of a grid, on one machine. They are not proven, and an input between two points can still behave differently.

## The grid

Made by code from the recorded inputs, the same way for every function (`fronts.grid`), at most 48 points, and only inputs on which the original returns a value within a quarter of a second:

- 16 recorded inputs, evenly spread from the smallest to the largest, both ends included
- a ladder: the largest and the middle one, with every list cut to 0, 1, 2, 4, 8, 16 and 32 items
- one long and one short: each list argument in turn at full length while the others have one item
- wide and tall: for a list of lists, one long row, and many rows of one item
- larger than recorded: the largest one with its lists four times as long
- 8 recorded inputs with small random changes, for other argument values
- for SymPy functions that also work in other domains than whole numbers: 8 of the recorded inputs with fractions instead (K = QQ). The change only touches K = ZZ, but the test for it runs on every call

A project can hand in its own grid instead. For pypdf's `bits2byte` it is every bit depth (1, 2, 4, 8), with 1 and 3 colors, with and without scaling, at 0x0, 1x1, 4x4, 5x3, 8x8, 16x16, 33x7, 64x64, 300x300, one row of 20,000, one column of 2,000,
and data that is too short, plus 1000x1000 at 4 bits.

## Not slower

Old and new run in turn in one process, 101 short rounds of about 0.3 ms for a point (fewer, but at least 15, when one call takes longer than 10 ms). The point is **suspect** when the low end of the 99% bootstrap range of new time / old time (middle of the rounds) is above 1 + the noise limit. A suspect point is measured twice more, each
time in a fresh process with 201 rounds of 0.5 ms. It counts as slower only when it is suspect all three times. One slower point refuses the change.

**The noise limit** is set before any rewrite is looked at: every function is measured against a second copy of itself, over its whole grid. The limit is the smallest of 1%, 2%, 3% and 5% at which at most 1 in 100 functions is refused against itself.
It is then written here and not changed again.

**Set on Dec 22 at 16:00 UTC: 1%.** 93 copies were measured (`runs/fronts/calibration.json`). With a limit of 0%, 13 of them were refused, with 1% none. The memory count was the same for both copies in every Python function on whole numbers. It wasn't for two functions with fractions (K = QQ),
where the original's own code runs either way, so memory isn't compared there. For TypeScript, an average over many calls differed by up to 3 bytes, so 16 bytes are allowed for TypeScript and Java.

## No more memory

- **Python:** the peak of what Python allocates during one call (`tracemalloc`), smallest of three calls. It is an exact count, so the limit is 0 bytes more, unless the runs against a copy show that it isn't exact.
- **C++:** the peak of what `operator new` hands out. **Java** and **TypeScript** give no peak, so there it is all that one call allocates, garbage included.
- **Lasting memory (Python):** what is still allocated after the whole grid has run and the results are gone, against a fresh copy of the original. A rewrite may hold functions only, so no tables at module level. A default value that isn't a plain constant and a
  literal of more than 64 bytes that the original doesn't have are refused, because both stay in memory. The size of the compiled code is written down, but doesn't refuse a change.

## What goes through it

1. Planted changes first, to see that the gate works: one that is faster but needs more memory, one that is faster but slower on tiny inputs, one that keeps a cache, one that is a little slower everywhere, and one that is better on every front.
2. pypdf's `bits2byte`: the current patch, then new versions by the model, with the failing front and size as feedback.
3. Every change with a proof that was kept before: 41 in SymPy, 32 in PyTorch, and the 40 of the four runs of the first A/B test on PathFinder. They were written for the old rule, so this counts how many happen to meet the new one. They get no second try in this count.

The numbers are reported as they come, also when few survive.
