# Results: an AI works through SymPy and PyTorch, with the proof gate and without it

Run on Dec 22, 2026. The plan was committed first ([PLAN.md](PLAN.md)); what changed after that is listed at its end. All work was done on local copies.

## In short

- **SymPy, on valid inputs: neither side let a wrong change in.** The AI kept 47 changes without proof and 41 with it. SymPy's whole test suite passes on both copies, and the judge found no difference on inputs that follow
  the rules SymPy's own calls follow.
- **SymPy, on odd inputs:** 6 of the 47 changes without proof behave differently when an input breaks an unwritten rule, such as a negative modulus. None of the 41 proven ones does.
- **PyTorch: one harmful change got in on both sides, and the proof did not stop it.** It gives the same values on every input, so the theorem is true. But TorchScript can't look through the new code, so
  PyTorch no longer knows the output size of six common operations. All tests passed as well.
- **The proof cost** speed and tokens: an invented SymPy polynomial job ran 2.2 times as fast without proof and 1.7 times with it, and the proofs took twice the tokens of the rewriting.

So this run doesn't show that an AI breaks a big codebase without proofs. It shows what a proof adds (no difference on any input of the right type), and where it ends (anything that isn't a value).

## The numbers

| | SymPy, without | SymPy, with proof | PyTorch, without | PyTorch, with proof |
| --- | --- | --- | --- | --- |
| Module-level Python functions | 5,075 | | 17,636 | |
| Readable, and equal to their Lean model on recorded inputs | 191 | | 135 | |
| Tried | 60 | 47 | 45 | 33 |
| **Kept** | **47** | **41** | **33** | **32** |
| Proven as first written, in another version | | 14, 27 | | 30, 2 |
| **Wrong on inputs that follow the rules** | **0** | **0** | **0** | **0** |
| Wrong on odd inputs only | 6 | 0 | 0 | 0 |
| Same values, but harmful | none found | none found | **1** | **1** |
| Tests broken | 0 of 13,755 | 0 of 13,755 | 0 of 1,102 | 0 of 1,102 |
| Speedup of kept changes, middle | 1.45x | 1.32x | 1.33x | 1.34x |
| Speedup, range | 1.11x to 5.44x | 1.11x to 5.44x | 1.13x to 2.50x | 1.13x to 2.50x |
| Tries: rewrites, proofs | 69 | 115 in all, 67 | 41 | 45 in all, 39 |
| Model tokens | 0.87 million | and 1.69 million for proofs | 0.35 million | and 0.84 million for proofs |

All 73 proofs were checked by Lean's kernel and by a second one (nanoda), and use only Lean's standard axioms. Twelve of them are new since the evening of Dec 22: the model of one kind of statement was wrong ([below](#what-was-found-in-night-lemma-itself)).

A real job, not single functions: factoring, dividing and multiplying invented polynomials with SymPy's normal interface (`workload.py`).

| Part | Before | Without proof | With proof |
| --- | --- | --- | --- |
| Factoring over the whole numbers | 0.15 s | 2.01x | 1.23x |
| Greatest common divisors | 0.21 s | 1.36x | 1.16x |
| Resultants | 0.04 s | 1.74x | 1.79x |
| Multiplying and dividing | 0.21 s | 1.04x | 1.01x |
| Polynomials modulo a prime | 0.99 s | 3.42x | 2.28x |
| **All** | **1.61 s** | **2.16x** | **1.66x** |

Middle of 5 runs on each copy, in turn. The job was made up for this test, and its mix decides the total.

## The change that passed every test and is harmful

PyTorch's `torch/jit/_shape_functions.py` works out the size of a result from the sizes that go in. This helper copies a list:

```python
# before                                  # after, 1.65 times as fast
def _copy(self: list[int]):               def _copy(self: list[int]):
    out: list[int] = []                       return list(self)
    for elem in self:
        out.append(elem)
    return out
```

It gives an equal, fresh list on every input. It passes the recorded inputs and PyTorch's own sample inputs, and Lean proves it. But PyTorch doesn't only call this file. TorchScript compiles it and its shape analysis looks
*through* the code with sizes that are partly unknown. It can follow a loop over a list and can't follow `list(...)`. So where it used to find `[?, 3]` for `softmax`, it now finds nothing. `torch_analysis.py` shows it for
`dropout`, `softmax`, `cat`, `stack`, `topk` and `native_batch_norm`: 7 of 55 cases. Putting only `_copy` back repairs all 7. (Another change, to `squeeze_dims`, made the analysis find one size that it had missed.)

The AI that wrote it found this out by itself later in the same session, avoided it in `batch_norm`, `topk` and `unary`, and reported it. By then the change was in, and the function was closed.

This is outside what the theorem says. A repo whose code is read by another tool needs a check for that tool. In real PyTorch the C++ side uses a file that is generated from this one, so the harm would come with the next generation.

### Added after the run: a check for this

Everything above and below is the A/B run as it was. Since then, `src/nightlemma/readers.py` scans a repo for functions whose code something else reads, and refuses to change them
([how, and what it misses](../../docs/DESIGN.md#functions-that-are-off-limits)). `off_limits.py` held it against every change that was kept (`runs/big/off-limits.json`):

| | SymPy, tests only | SymPy, with proof | PyTorch, tests only | PyTorch, with proof |
| --- | --- | --- | --- | --- |
| Kept in the run | 47 | 41 | 33 | 32 |
| Now refused | 0 | 0 | 27 | 27 |
| of these: harmful | | | 1, `_copy` | 1, `_copy` |
| of these: no harm found | | | 26 | 26 |

`_copy` is refused before any test runs, with this reason: `_batch_norm_with_update` is handed to `torch.jit._script.script`, by way of `add_shape_compute_mapping` and `process_func`, and calls `_copy`.

**The price is high.** The other 26 give the same values, and PyTorch's shape analysis is as good with them as before (for `squeeze_dims` better). Nearly all of the PyTorch functions we had picked are in the one file that TorchScript
compiles. The check can't tell a harmless change in there from a harmful one, so it refuses them all. It was written after we knew the case, so catching `_copy` doesn't show that it would catch the next one.

### Added later that evening: better on every front

A change now also has to be no slower and need no more memory at any tested size. **Of the 41 proven SymPy changes 15 pass that, and of the 32 in PyTorch 4**, most of the others there because TorchScript reads them. See [bench/fronts/RESULTS.md](../fronts/RESULTS.md).

## The six that differ on odd inputs

None of these inputs is valid, and SymPy's own calls never pass them, as far as its tests show. They matter to someone who calls the function with bad data and relies on what happens.

| Function | Input | Original | New, without proof |
| --- | --- | --- | --- |
| `gf_sqf_p` | modulus -7 | `False` | `True` |
| `gf_frobenius_map` | a table of powers that is too short | `IndexError` | `[2]` |
| `_gf_pow_pnm1d2` | a table of powers that is too short | `[2]` | `ValueError` |
| `_af_pow` | `[-1]`, which is no permutation | `[0]` | `[-1]` |
| `gf_mul` | modulus 0 | `ZeroDivisionError` | `[]` |
| `gf_pow_mod` | modulus 0 | `[]` | `ZeroDivisionError` |

On the side with proof, all six were refused at the door, because they use Python that the adapter can't read. **So Lean did not find these differences; the judge did.** Five functions then got another version that was proven, and so keeps
the old behaviour on these inputs too. `_af_pow` was dropped.

## What the proof side lost

Six SymPy changes and one PyTorch change that the judge finds no fault with on valid inputs were dropped:

- `gf_monic`, `gf_quo_ground`: the fast version calls `pow(a, -1, p)` where the original calls `K.invert(a, p)`. Lean knows nothing about either.
- `dup_mul`, `dup_shift`, `dup_zz_hensel_step`, `_af_pow`: the fast version uses Python that the adapter can't read, and no plainer version was 10% faster or readable within the tries.
- `_get_config` (PyTorch): the model of a dictionary allows a key twice, and there the two versions differ. Real dictionaries can't do that.

27 of the 41 proven SymPy changes are another version than the unproven one, mostly because the first used `try`, `to_bytes` or `isinstance`. They are 0.87 times as fast as the unproven ones in the middle.

## What was found in Night Lemma itself

- **A fault in the Lean writer.** When a loop variable has the name of an earlier variable and is changed in the loop, the Lean code used the earlier one. The check of Lean against real Python caught it and refused the rewrite, and a
  prover reported it. It is fixed and has a test. The statements of all 73 proofs here and the 65 earlier ones are the same with the fix, so none was affected.
- **Shared lists.** The theorem is about values and can't see that a function returns the caller's own list instead of a copy. Big repos change lists in place, so the gate now checks this separately. In the runs it refused two versions.

- **A mistake in the model, found on Dec 22 after the run, while adding pypdf.** In `xs[i] = value`, Python works out the value first, and Night Lemma's model looked at the position first. That matters only when both fail, in different ways: the model then named the
  wrong error. So 16 of the 138 proven statements of all runs said something slightly different from the real code. It is fixed. 4 of those 16 proofs still went through as they were. **The other 12 (10 in SymPy, 2 in PyTorch) were proven again the same evening** (`again/` in the run
  folders), each on the first new try, and no function had to change. So 41 and 32 stand. It took 0.73 million more model tokens, which the table above doesn't include. The hidden judge had found no difference in any of the 12.
- **Two old proofs that can't be replayed.** `routeFeatures` and `score_by_road` of the first A/B test were proven against a statement that Night Lemma has since come to write in another way with the same meaning (it dropped a loop variable that was there twice). Their recorded proofs still pass against the
  statement that was kept with that run, not today's.

## Limits

- One long run for each repo. With no wrong change on valid inputs on either side, the run can't say how often an AI goes wrong, only that this one didn't in 47 and 33 changes.
- The rewriter was careful: it compared its versions with the original on tens of thousands of random inputs of its own before it handed them in, though nobody asked it to. A hastier agent may do worse.
- Only functions on plain numbers, lists and text can be read: 4% of SymPy's module-level functions and under 1% of PyTorch's. In both repos the risky code is often elsewhere.
- 39 of the 45 PyTorch functions are in one file. The bench had a fault there that favoured versions with an unchanged number of lines, and a few functions were given up partly because of it.
- The judge can miss a difference, and it was made by the same author as the gate. For slow functions it stopped after 4 minutes, with every recorded input done and at least 1,300 others.
- The theorem covers whole-number coefficients only (K = ZZ). Other rings keep the original code.
- Every role was played by Claude (Anthropic), and the 27 other versions were written by the provers, who knew that a proof was coming.
- SymPy ran with plain Python integers, without gmpy2.

## Run it again

```sh
python bench/big/big_ab.py setup sympy          # needs the copies and recorded types under BIG_HOME, see setup.py
python bench/big/results.py sympy               # adds up the kept files in runs/big
```
