# The last check of `bits2byte` before a pull request

What was planned is in [CHECK_PLAN.md](CHECK_PLAN.md), which was committed before any timing. The base is commit `e9e5e79`. Two versions of the change were checked:

- **pushed:** commit `3014efd` on the branch `pi-bits2byte` of the fork. One file, 60 lines in, 22 out.
- **simpler:** made because of this check. One file, 47 lines in, 22 out, and one helper function where the pushed version has two. It is in [`runs/pypdf/simpler`](../../runs/pypdf/simpler), and **not in the fork yet**.

## Verdict

**Open it with the simpler version and a test, not with what is on the branch now. And say plainly that few PDFs gain.**

| For | Against |
| --- | --- |
| Same results on every picture found, on 20,000 random inputs and on six Python versions | It rarely matters: 22 of 1,396 PDFs use the function, and 6 of them get at least 1.5 times as fast |
| Up to 4.3 times as fast on a real PDF, and none got slower beyond the noise | Over the whole set, 0.28% of the time goes away |
| Never slower at any of 185 shapes on CPython 3.10 to 3.15 | On PyPy, 2-bit pictures around 64x64 can take up to 1.7 times as long |
| pypdf merges changes like this one, and nobody has tried this one | 25 lines more, and two ways through a function that had one |
| No rule forbids it | The branch has no test yet, and pypdf's own tests don't notice when the new way is broken |

## What it is worth

**It rarely matters.** The sets are whole collections, and no file was left out afterwards. Every file is in [`files.csv`](../../runs/pypdf/check/files.csv), with those that can't be opened.

| | All four sets | Of these, D: the web crawl |
| --- | --- | --- |
| PDFs | 1,396 | 1,000 |
| PDFs that use the function | 22 (1.6%) | 14 (1.4%) |
| Pictures that could be extracted | 110,660 | 41,206 |
| Calls of the function | 882 (0.8%) | 845 (2.1%) |
| Time to open every file and extract every picture | 896 s | 643 s |
| Time saved, simpler version | 2.5 s (0.28%) | 2.2 s (0.34%) |

- 115 of the 882 calls take the new way for large pictures. 767 are too small for it and stay in the loop, and 726 of those are in a single file.
- 868 calls have 4 bits per sample, and 14 have 2. All have one color per pixel. The sizes go from 2x4 to 2262x2156.
- In 13 of the 22 files the gain is more than 5%. The middle file gains 9%.
- A file that has such a picture and little else gains a lot. That's the case for the change.

| Set | File | Pictures | Calls (new way) | Largest | Before, ms | Simpler, ms | Times as fast | Pushed |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| A | `png-predictors-low-bit-depth.pdf` | 6 | 4 (4) | 256x250, 2-bit | 39 | 19 | 2.09 | 2.04 |
| B | `tika-972962.pdf` | 256 | 11 (11) | 552x630, 4-bit | 1,228 | 1,142 | 1.08 | 1.09 |
| B | `tika-976488.pdf` | 24 | 15 (15) | 133x133, 4-bit | 383 | 363 | 1.05 | 1.07 |
| C | `000141.pdf` | 2 | 1 (1) | 976x468, 4-bit | 156 | 120 | 1.30 | 1.32 |
| C | `000352.pdf` | 15 | 1 (1) | 444x307, 4-bit | 44 | 31 | 1.43 | 1.03 |
| C | `000594.pdf` | 1 | 1 (1) | 704x671, 4-bit | 67 | 27 | 2.46 | 2.50 |
| C | `000762.pdf` | 51 | 1 (1) | 639x1034, 4-bit | 708 | 639 | 1.11 | 1.04 |
| C | `000859.pdf` | 20,909 | 3 (0) | 25x249, 4-bit | 23,531 | 23,496 | 1.00 | 1.00 |
| D | `0000017.pdf` | 1 | 1 (1) | 2262x2156, 4-bit | 536 | 125 | 4.28 | 4.27 |
| D | `0000075.pdf` | 1 | 1 (1) | 75x75, 4-bit | 32 | 31 | 1.02 | 1.02 |
| D | `0000345.pdf` | 178 | 1 (0) | 23x47, 4-bit | 1,150 | 1,188 | 0.97 | 1.00 |
| D | `0000350.pdf` | 30 | 13 (0) | 16x16, 4-bit | 45 | 44 | 1.02 | 1.00 |
| D | `0000352.pdf` | 28 | 1 (1) | 144x149, 4-bit | 305 | 298 | 1.02 | 1.00 |
| D | `0000420.pdf` | 2 | 1 (1) | 479x156, 4-bit | 87 | 78 | 1.12 | 1.07 |
| D | `0000560.pdf` | 2,416 | 726 (0) | 605x4, 4-bit | 5,560 | 5,504 | 1.01 | 1.00 |
| D | `0000612.pdf` | 350 | 12 (0) | 4x387, 4-bit | 2,088 | 2,026 | 1.03 | 0.99 |
| D | `0000624.pdf` | 53 | 53 (53) | 640x440, 4-bit | 2,189 | 833 | 2.63 | 2.51 |
| D | `0000654.pdf` | 65 | 14 (14) | 501x39, 4-bit | 406 | 407 | 1.00 | 1.05 |
| D | `0000749.pdf` | 1 | 1 (1) | 669x113, 4-bit | 16 | 9 | 1.78 | 1.70 |
| D | `0000796.pdf` | 19 | 12 (0) | 20x20, 2-bit | 92 | 91 | 1.01 | 1.06 |
| D | `0000850.pdf` | 40 | 1 (1) | 724x1089, 4-bit | 294 | 223 | 1.32 | 1.26 |
| D | `0000879.pdf` | 8 | 8 (8) | 860x1209, 4-bit | 377 | 110 | 3.42 | 3.45 |

Middle value of five runs each, old and new in turn, with Python 3.13. The pictures of all 22 files have the same bytes before and after, and the messages are the same, apart from a memory address that one message of pypdf prints. What is below 1.00 is noise: those files make a few calls for tiny pictures.

**Memory:** the peak of a whole extraction is the same within a few KB, up or down, which is also how much two runs of the same code differ, out of 0.7 to 42 MB. The code itself is about 1 KB longer. The work of the function needs the same memory or less.

**Files left out by circumstances, not by choice:**

- 242 of the 326 files that pypdf's tests download could not be had here, most of them attachments on GitHub ([`not_fetched.csv`](../../runs/pypdf/check/not_fetched.csv)). Set B is the other 84.
- 17 of the 1,396 files can't be opened to the end by pypdf, before or after: 12 are encrypted, 5 are damaged. Two more were not done after 5 minutes.
- 477 pictures raise an error in pypdf, most of them because a decoder is missing on this machine.
- The plan said 1,399 files. Set B first had 9 wrong ones, because a mistake in the download script gave them the address of another file. Six of them could be fetched properly and were run again.

## Is it solid?

**Same answers.** On Python 3.10, 3.11, 3.12, 3.13, 3.14 and 3.15 beta 4, old and new agree on all 775 different calls that the PDFs make, and on 20,000 random ones: bytes, warnings and errors.

**Speed at every size, on CPython.** On each of the six versions, both versions of the change were timed at the 185 shapes of the gate, in turn with the original. **Neither is slower at any of them on any version.** The middle shape takes 87 to 95% of the time, and the best one about 1%. Measured against a copy of itself, the original gives ratios from 0.92 to 1.04, so that is the noise.

**Memory of a call.** Once Python's own stock of reusable small objects is filled, the simpler version needs no more at any of the 185 shapes on any of the six versions, and less at up to 81 ([`steady.py`](steady.py)). The gate empties that stock before each call. Counted that way, up to 112 bytes more show up at 16 to 34 shapes on 3.10, 3.11, 3.14 and 3.15,
and 3.10 also keeps 1 KB once, for the caches of the new code. It doesn't grow with more calls. On 3.12 and 3.13 the gate passes as it is.

**PyPy is where the pushed version fails.** pypdf's CI also runs PyPy 3.12. Only PyPy 7.3.15 with Python 3.9 could be had here. It is too old to import pypdf, so the function was timed alone. The answers are the same on 5,000 random inputs. Time compared with the original, where below 1 is faster. The middle of three runs with small pictures first, and one run with large ones first:

| Picture | Pushed, small ones first | Simpler, small ones first | Pushed, large ones first | Simpler, large ones first |
| --- | --- | --- | --- | --- |
| 8x8, 4-bit | 1.03 | 1.03 |  |  |
| 20x20, 2-bit | 0.94 | 0.95 |  |  |
| 64x64, 2-bit | 1.08 | 0.42 | 2.65 | 1.39 |
| 64x64, 4-bit | 0.56 | 0.27 | 0.75 | 0.43 |
| 133x133, 2-bit | 0.68 | 0.31 | 1.78 | 0.89 |
| 133x133, 4-bit | 0.41 | 0.21 | 0.93 | 0.51 |
| 640x440, 4-bit | 0.29 | 0.19 | 0.72 | 0.52 |
| 1000x1000, 4-bit | 0.21 | 0.20 | 0.65 | 0.63 |

- PyPy compiles while it runs, and how well it compiles the old loop depends on which pictures came first. With small pictures first, nothing is slower than the noise. With pictures of 32x128 and 64x64 first, the old loop comes out 2.5 times as fast as otherwise, and then the new ways can lose.
- In that order the pushed version took up to 4.2 times as long, for 2-bit pictures of about 4,000 samples. That is a trade, which Vivek's rule forbids. The simpler version took up to 1.7 times as long there, some 25 microseconds, and was never slower with 4 bits, which 868 of the 882 real calls have.
- One bit per sample can lose more, but pypdf never passes that.
- The newer PyPy of the CI may behave differently. This is the one point that is left open.

**pypdf's tests.** The same 2,775 pass before and after, with both versions, and so do 121 of the tests that need a download, for the files that could be had. 303 more need files that could not.

**But those tests don't check the new way.** With an error planted in it on purpose, all of them still pass: their pictures are too small to reach it. [`proposed_test.py`](proposed_test.py) closes the gap. It goes through both ways for 1, 2, 4 and 8 bits, passes with the old code and the new,
and fails for each of the seven mistakes planted in the simpler version. With it, 2,791 tests pass. It is not in the fork yet.

**Odd arguments.** 17 of 55 differ, the same ones on every version. pypdf itself never passes any of them:

- a bit depth that isn't 1, 2, 4 or 8, where the old code gave bytes without a meaning and the new one gives others or an error,
- a `memoryview`, a list or a text as data for a large picture, where the old code worked or failed in another way,
- a size with one or three numbers.

`bytearray` works as before. The function is in a private module, and its only caller passes `bytes` and 2 or 4.

## What the proof covers

Both versions are proven, each on its own. The simpler one passed Lean's kernel and nanoda, and again in an empty folder, where the same proof fails for five planted mistakes ([`recheck.txt`](../../runs/pypdf/simpler/recheck.txt)). Claude wrote it and its proof by hand after this check, not the overnight loop. For that, Night Lemma had to learn slices whose step is a variable.

The Lean theorem: for `bytes` and 1, 2, 4 or 8 bits, any size, any number of colors, short data included, the new version gives the same bytes, warning and kind of error. It is about a translation of the code, which was tested against Python, not proven. Speed and memory are measured, never proven.

## pypdf's rules

Read: `CONTRIBUTING.md`, `docs/dev/`, the workflows, and `pyproject.toml`.

| Rule | State |
| --- | --- |
| The description and the replies are written by a person | Vivek's to do |
| The AI tool and model are named | Vivek's to do in the text; the commit already names a co-author |
| The title starts with a prefix, here `PI:` | the commit has it |
| Few open pull requests at a time | he has none there |
| A change comes with tests | **missing on the branch**, ready here |
| ruff, mypy, complexity | nothing new |
| Changelog | written by the maintainers |
| Sign-off, CLA, template | none asked |

The function's cases for 1 and 8 bits are never used by pypdf itself. They were there before, and a maintainer may still ask about them.

## Has anyone tried it?

No. Issues, discussions and pull requests, closed ones too, have five hits for the function: it came with #1967, and #3820, #3929, #3938 and #3761 fixed or tested its results. #3513, open, tidies other code. None is about speed.
Changes of the same kind were merged: #4312 decodes a PNG filter a row at a time, #3854 removes a loop over pixels, and #4567, by an outside contributor, came with 14 tests and a table that also showed the case that got slower. Of the pull requests marked `PI:`, four were ever closed without a merge, none about pictures.

## Corrections

- "Whole PDFs 1.9 times as fast" was true for two PDFs made for the test. Real ones that use the function go from no gain to 4.3 times, and the middle one gains 9%.
- "2,775 tests pass" is true, but none of them ran the new way for large pictures.
- "Better on every front" was measured on Python 3.13 only. It holds for speed on CPython 3.10 to 3.15, and not on PyPy.
- 86 ms to 1.8 ms for a gray 4-bit picture of 1000x1000 stands, for the function alone.
