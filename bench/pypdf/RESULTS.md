# A change for a real project: `bits2byte` in pypdf

Night Lemma took one function of [pypdf](https://github.com/py-pdf/pypdf), found a faster version by itself, and proved in Lean that it does the same. Nothing was sent to pypdf.
The patch is [`runs/pypdf/bits2byte.patch`](../../runs/pypdf/bits2byte.patch), made against commit `8ce5fdb` of 22 December 2026.

`bits2byte` unpacks pictures that store two or four bits per sample, so that each sample gets a byte of its own. The old version goes through the picture one sample at a time.

## What changed

The new version splits all bytes of the picture at once, first into halves of four bits, then two, then one, until each byte holds one sample. `bytes.translate` and slice assignment do that inside Python's C code.
One lookup table then scales the samples, and a short loop copies row by row and drops the padding at the end of each row. The size check, the warning about missing data and the padding stay as they were.

## Is it the same?

**The theorem:** for every configuration, every `data`, `size`, `colors` and `scale`, negative and empty sizes and short data included, and `bits` of 1, 2, 4 or 8, the new version returns the same bytes, raises the same kind
of error and writes the same warning.

- Lean's kernel and nanoda, a second kernel, accept the proof. It uses only the three standard axioms. `recheck.py` did this again in an empty folder, and the same proof fails for four planted mistakes (`runs/pypdf/recheck.txt`).
- **`bits` is limited on purpose.** The only place in pypdf that calls the function passes 2 or 4, and pypdf's own test passes 8. For other values, such as 3, the old and the new version differ.
- The theorem is about a Lean translation of the code. That the translation means the same as the real code is tested, not proven: on 145 inputs, against real Python.
- It says nothing about speed or memory, or about the text of an error.
- Without Night Lemma in between, old and new also agree on 60,000 random inputs, error texts included, and on every picture in the PDFs that come with pypdf (`measure.py`).

## Is it faster?

Middle value of repeated runs on one machine, Python 3.13 (`runs/pypdf/measure.json`).

| Picture | Before | After | |
| --- | --- | --- | --- |
| 1000x1000, 2-bit gray | 87.7 ms | 3.5 ms | 25 times as fast |
| 1000x1000, 4-bit gray | 91.0 ms | 1.7 ms | 52 times |
| 1000x1000, 4-bit color | 295.7 ms | 7.2 ms | 41 times |
| 64x64, 4-bit gray | 0.34 ms | 0.03 ms | 10 times |
| 16x16, 4-bit gray | 0.019 ms | 0.022 ms | a little slower |
| 4x4, 4-bit gray | 0.002 ms | 0.020 ms | slower |
| 1x20000, 2-bit gray | 3.0 ms | 3.4 ms | a little slower |
| **Whole PDF:** A4 scan at 200 dpi, 4-bit gray, opened and extracted | 807 ms | 463 ms | 1.7 times |
| **Whole PDF:** 800x600, 4-bit color | 311 ms | 153 ms | 2.0 times |

The two PDFs were made for this test. The rest of the time goes to other steps, such as saving the picture as PNG.

## What a maintainer may ask

- **Memory:** the peak is about 1.5 times the old one for ordinary pictures (3.0 MB instead of 2.0 MB for a million samples). For very narrow ones it is more: 5.5 times for a picture one sample wide with two bits. pypdf limits the size of the result
  (75 MB by default), and the unpacked data before the padding is dropped can be up to four times that size for such a picture, with one more copy while it is made.
- **How common is this?** Pictures with two or four bits are rare. In the PDFs that come with pypdf, 4 of 135 pictures use the function.
- **Tests:** pypdf's 2,769 tests that need no download give the same outcome before and after; 43 are skipped on both. Tests that download files were left out. mypy was not run. pypdf's own ruff settings find nothing in the changed lines.
- **Is someone else on it?** On 22 December none of the 98 open pull requests changed this function.

## How the tool got there

One AI session (Claude, by Anthropic) got the function, the file it lives in, the rules and a list of what the checker can read. It didn't get the version that Claude had tried by hand before. It handed in four rewrites. The first three were refused because Night Lemma could not
read them, not because they were wrong. The fourth passed the inputs, pypdf's tests and the timing. The proof went through on the fifth try and has about 560 lines. Every attempt is in `runs/pypdf/functions/bits2byte/`.

Before the run, Night Lemma had to learn raw bytes, `& | ^ ~`, `:=` in a test, warnings, an outside object with fields, and assumptions such as the one on `bits`. That took more work than the function itself.

pypdf's rules say that a person writes the pull request and the replies, and that the AI tool and model are named.

## Run it again

    git clone https://github.com/py-pdf/pypdf $PYPDF_HOME/pypdf     # and two worktrees of 8ce5fdb: start and new
    python bench/pypdf/desk.py open FOLDER      # the desk for a model
    python bench/pypdf/apply.py                 # the kept change into `new`, and the patch
    python bench/pypdf/suite.py $PYPDF_HOME/new OUT.json
    python bench/pypdf/measure.py OUT.json
    python bench/pypdf/recheck.py
