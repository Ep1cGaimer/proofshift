# A change for a real project: `bits2byte` in pypdf

Night Lemma took one function of [pypdf](https://github.com/py-pdf/pypdf), found a faster version by itself, and proved in Lean that it does the same. Nothing was sent to pypdf.
The patch is [`runs/pypdf/every-front/bits2byte.patch`](../../runs/pypdf/every-front/bits2byte.patch), made against commit `8ce5fdb` of 22 December 2026.

`bits2byte` unpacks pictures that store two or four bits per sample, so that each sample gets a byte of its own. The old version goes through the picture one sample at a time.

**Read [CHECK_RESULTS.md](CHECK_RESULTS.md) before quoting anything from this page.** It has the later check on 1,396 real PDFs, on six Python versions, and of pypdf's rules: the change is right, few PDFs gain from it, and it needs a test. The check also led to a shorter version, [`runs/pypdf/final`](../../runs/pypdf/final), which keeps the original loop for small pictures and is the one for the pull request. This page is about the second one, which is slower on PyPy at some sizes.

**This is the second version.** The first was 50 times as fast on big pictures, but nearly four times as slow on 8x8 ones, about 100 times as slow on empty ones, and it needed 1.5 times the memory. Under the rule that a change must be better or equal on every front
([bench/fronts](../fronts/PLAN.md)) it fails on 87 of 185 tested shapes for speed and on 158 for memory. It is still in `runs/pypdf/`, and should not be used.

## What changed

- **Larger pictures** are unpacked a row at a time. Each byte of the row is split into halves of four bits, then two, then one, with `bytes.translate` and slices, which run inside Python's C code. One row at a time needs hardly any extra memory.
- **Small and narrow pictures**, and single long rows, keep a loop over the samples, with a little less work in it. Below 8 rows, 32 samples in a row or 4,096 samples in all, making the lookup tables costs more than it saves.
- The size check, the warning about missing data and the padding stay as they were.

## Is it the same?

**The theorem:** for every configuration, every `data`, `size`, `colors` and `scale`, negative and empty sizes and short data included, and `bits` of 1, 2, 4 or 8, the new version returns the same bytes, raises the same kind
of error and writes the same warning.

- Lean's kernel and nanoda, a second kernel, accept the proof. It uses only the three standard axioms. `recheck.py` did this again in an empty folder, and the same proof fails for five planted mistakes (`runs/pypdf/every-front/recheck.txt`).
- **`bits` is limited on purpose.** The only place in pypdf that calls the function passes 2 or 4, and pypdf's own test passes 8. Other values, such as 3, are not covered.
- The theorem is about a Lean translation of the code. That the translation means the same as the real code is tested, not proven: on 145 inputs, against real Python.
- It says nothing about speed or memory, or about the text of an error.
- Without Night Lemma in between, old and new also agree on 60,000 random inputs, error texts included, and on every picture in the PDFs that come with pypdf (`measure.py`).

## Is it better on every front?

Speed and memory are **measured, not proven**, on one machine with Python 3.13.

- **The gate:** 185 shapes, from 0x0 to 1000x1000, with every bit depth, one and three colors, with and without scaling, one long row, one narrow column, rows that end inside a byte, and data that is too short. It was not slower on any of them, and the peak memory of a call was never higher.
- **150 random shapes that the model and the gate had never seen** (`unseen.py`): the same results on all of them, faster on all of them, by 2% at least, and never more memory.

| Picture | Before | After | | Peak memory of a call |
| --- | --- | --- | --- | --- |
| 1000x1000, 2-bit gray | 131.8 ms | 2.6 ms | 51 times as fast | 2,000,310 to 2,000,186 bytes |
| 1000x1000, 4-bit gray | 85.8 ms | 1.8 ms | 47 times | 2,000,310 to 2,000,186 |
| 1000x1000, 4-bit color | 380.1 ms | 4.2 ms | 90 times | 6,000,310 to 6,000,186 |
| 64x64, 4-bit gray | 349 µs | 62 µs | 5.6 times | 8,406 to 8,346 |
| 16x16, 4-bit gray | 18.9 µs | 16.0 µs | 1.18 times | 602, the same |
| 8x8, 4-bit gray | 5.48 µs | 5.05 µs | 1.09 times | 249, the same |
| 4x4, 4-bit gray | 1.79 µs | 1.64 µs | 1.09 times | 201, the same |
| 0x0 | 0.39 µs | 0.38 µs | about the same | 144, the same |
| 1x20000, 2-bit gray | 2.92 ms | 2.40 ms | 1.22 times | 40,246 to 40,218 |
| 3x20000, 4-bit gray | 6.25 ms | 5.68 ms | 1.10 times | 120,246 to 120,218 |
| **Whole PDF:** A4 scan at 200 dpi, 4-bit gray, opened and extracted | 708 ms | 375 ms | 1.9 times | |
| **Whole PDF:** 800x600, 4-bit color | 261 ms | 141 ms | 1.9 times | |

Middle value of repeated runs (`runs/pypdf/every-front/measure.json`). The two PDFs were made for this test, so 1.9 is not what a real PDF gets: of the 22 real ones that use the function, the middle one gains 7% and the best is 4.3 times as fast. The rest of the time goes to other steps, such as saving the picture as PNG.

## What a maintainer may ask

- **More code:** 60 lines come in and 22 go, with two helper functions and two ways through the function. The switch between them is the price of not being slower or hungrier anywhere. pypdf's own tests never reach the way for large pictures, so a test has to come with it: [`proposed_test.py`](proposed_test.py).
- **How common is this?** Pictures with two or four bits are rare. In 1,396 PDFs from four whole collections, 22 use the function.
- **Tests:** pypdf's 2,769 tests that need no download give the same outcome before and after; 43 are skipped on both. Tests that download files were left out. pypdf's own ruff and mypy settings find nothing new.
  The same holds on pypdf's code of commit `e9e5e79`, a few changes later: 2,775 tests pass with and without the change.
- **Is someone else on it?** On 22 December none of the 98 open pull requests changed this function.

## How the tool got there

One AI session (Claude, by Anthropic) got the function, the file it lives in, the rules, a list of what the checker can read, and the reason why the first version was refused. It handed in five rewrites. The first four were as fast and as lean, but Night Lemma could not read them.
The fifth passed the inputs, pypdf's tests, the timing, all 185 shapes and the translation, and its proof went through on the first try. It took 0.36 million tokens. Every attempt is in `runs/pypdf/every-front/functions/bits2byte/`.

Before the first run, Night Lemma had to learn raw bytes, `& | ^ ~`, `:=` in a test, warnings, an outside object with fields, and assumptions such as the one on `bits`. That took more work than the function itself.

pypdf's rules say that a person writes the pull request and the replies, and that the AI tool and model are named.

## Run it again

    git clone https://github.com/py-pdf/pypdf $PYPDF_HOME/pypdf     # and two worktrees of 8ce5fdb: start and new
    python bench/pypdf/desk.py open FOLDER      # the desk for a model
    python bench/pypdf/apply.py                 # the kept change into `new`, and the patch
    python bench/pypdf/suite.py $PYPDF_HOME/new OUT.json
    python bench/pypdf/measure.py OUT.json
    python bench/pypdf/unseen.py OUT.json
    python bench/pypdf/recheck.py
