# Before the pull request: one more check of `bits2byte`, planned before anything is measured

Vivek asked for a check without cherry-picked inputs: is the change solid, what is it worth in the real world, does it follow pypdf's rules, and has anyone tried it before? It is about commit `3014efd` on the branch `pi-bits2byte`, against `e9e5e79`, the commit before it.
This page was committed before a single file of the sets below was opened with a timer.

## The PDFs

Whole collections, taken by a rule that knows nothing about their pictures. No file is left out afterwards. A file that can't be fetched, opened or finished is listed as that.

| Set | What | Rule |
| --- | --- | --- |
| A | pypdf's own `resources/` and `sample-files/` | every `.pdf` |
| B | the files that pypdf's tests download | every one that this machine's network can reach; `tika-NNNNNN.pdf` comes from GovDocs1, where it is file `NNNNNN.pdf`, when GitHub's copy can't be reached |
| C | [GovDocs1](https://digitalcorpora.org/corpora/file-corpora/files/), about a million files from US government sites | the first zip, `000.zip`, every `.pdf` in it |
| D | [CC-MAIN-2021-31-PDF-UNTRUNCATED](https://digitalcorpora.org/corpora/file-corpora/cc-main-2021-31-pdf-untruncated/), PDFs of a web crawl | the first zip, `0000.zip`, every `.pdf` in it |

A and B were collected by people who test PDF software, so odd files are over-represented there. C and D are the ones that say something about real use, and D is the most recent.

## What is measured

1. **How often.** Every file is opened with `PdfReader`, and every image of every page is extracted (`page.images`), with the old code and a counter around `bits2byte`. Written down for each file: pages, images, errors, seconds, and for each call the size, bit depth, colors and scaling, and whether the new
   code would take the way for large pictures or the loop. A file gets 5 minutes.
2. **Same answers.** Every call found this way is made again with both versions, on every Python below. Bytes, warnings and errors must be the same. For every file that uses the function, all extracted images must have the same bytes.
3. **What it gains.** For every file with at least one call: opening it and extracting all its images, old and new in turn, 5 times each, the middle value, and the peak of `tracemalloc`. Files without a call run the same code before and after, so their gain is zero by construction, and they count as zero in every total and share.
4. **Totals:** the share of files and of images that reach the function, and the share of the whole set's extraction time that is saved. These are the headline, even if they are close to nothing.

## Solid

- **Python versions:** everything pypdf's metadata and CI name: 3.10 to 3.15 and PyPy, as far as they can be installed here. On each: the 185 shapes of the check on every front, the calls from the PDFs, and 20,000 random inputs. The switch at 4,096 samples was tuned on 3.13, so this is where it could fail.
  Every version is first measured against a copy of itself, to see the noise.
- **Tests:** pypdf's own tests, with those that need downloads as far as the files can be had.
- **Odd arguments:** bit depths other than 1, 2, 4 and 8, zero and negative sizes, `bytearray` and `memoryview` data, wrong types. The proof covers `bytes` and the depths 1, 2, 4 and 8 only.

## What decides

- **Don't open it as it is** when any answer, warning or error differs on a call that pypdf makes, when a test fails that passed before, when a supported CPython is slower or hungrier at a point of the grid, or when pypdf's rules forbid it.
- The real-world value doesn't decide by itself, but it is stated first, with the plain words "rarely matters" if that is what comes out.
