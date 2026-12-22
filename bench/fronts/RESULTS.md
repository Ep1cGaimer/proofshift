# No compromises: what survives

Run on the evening of Dec 22, 2026. The rule and the grid were committed first ([PLAN.md](PLAN.md)): a change is kept only when it is proven the same, faster overall, and at no tested size slower or in need of more memory. **The first is proven. Speed and memory are measured**, on one machine.

## The gate works on planted changes

`tests/test_fronts.py` plants them. Refused: a change that is much faster on long lists but needs more memory, one that is faster but slower on a list of one, one that keeps a table between calls, and one that is a little slower everywhere. A change that is better everywhere passes, and so does a copy of the
original. In 93 runs of a function against its own copy, none was refused at the noise limit of 1% (`runs/fronts/calibration.json`).

## pypdf

The first change to `bits2byte` fails: slower on 87 of 185 shapes and more memory on 158. The model then got the rule and the reason, and made a version that passes all 185, and also 150 random shapes that it had never seen. It is proven. See [bench/pypdf/RESULTS.md](../pypdf/RESULTS.md).

## Every change that was kept before

They were written for the old rule, which asked for a proof and 10% more speed on larger inputs. This counts how many happen to meet the new one. None got a second try.

| | PathFinder, four runs | SymPy | PyTorch |
| --- | --- | --- | --- |
| Kept with a proof, old rule | 40 | 41 | 32 |
| Slower somewhere | 16 | 22 | 6 |
| More memory somewhere | 18 | 15 | 8 |
| Code that something else reads | 0 | 0 | 27 |
| **Better or equal on every front** | **16** | **15** | **4** |
| Their speedup on larger inputs, middle | 1.90x | 1.33x | 1.24x |
| range | 1.36x to 3.02x | 1.14x to 5.30x | 1.16x to 1.92x |
| Inputs tested | 1,040 | 1,521 | 647 |

A change can fail on more than one front. All of them were faster overall. The lists are in `runs/fronts/every.json`, and `results.py` adds them up.

- **PathFinder:** the 16 are the same four functions in each of the four runs: `latency_summary`, `nearbyFeatures`, `routeFeatures` and `selectedBounds`.
- **SymPy:** 6 of the refused ones are slower only on calls that take less than a microsecond, such as an empty polynomial that the original hands straight back. 4 fail only because of how Night Lemma puts a change for whole numbers next to the original: calls with fractions now go through one more test, and that costs 6 to 9 ns.
- **PyTorch:** 27 of 32 are in code that TorchScript reads, so they were refused before. Of the other 5, 4 survive.
- **Close calls:** 3 in SymPy and 3 in PathFinder fail only because one call needs up to 64 bytes more. The rule makes no exception for that.

So about one in three of the old changes was better on every front. The others were trades, and the old rule didn't say so.

## Limits

- An input between two points of the grid can behave differently, and so can another machine or another version of Python.
- The gate can miss a slowdown of a few percent. A point is only refused when three measurements agree, so that noise doesn't refuse good changes.
- Memory is what the language's own allocator hands out during the call. For TypeScript and Java it is everything that one call allocates, because their engines don't report a peak.
- The compiled code of a change is often larger, by some kilobytes for a whole file. That is written down and doesn't refuse a change.
- Some functions had few usable inputs: `conv1d` in PyTorch only 3, because the recorded ones are few.
- In a first pass, 14 SymPy functions that only ever get whole numbers were also timed with fractions, which the plan doesn't ask for. They were measured again without them. No verdict but one changed: `gf_from_dict` could not be measured at all before, and survives.

## Run it again

```sh
python bench/fronts/calibrate.py OUT.json    # every function against a copy of itself
python bench/fronts/every.py OUT.json        # every kept change; needs the copies of SymPy and PyTorch, see bench/big
python bench/fronts/results.py
```
