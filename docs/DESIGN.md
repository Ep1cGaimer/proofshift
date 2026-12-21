# How Night Lemma works

Goal: let an AI speed up code all night without anyone having to trust it. A model may write anything it likes. Only plain
code and a proof kernel decide what is kept.

```
 source (Python, TypeScript)
   │  adapter for each language: strict subset, typed
   ▼
 shared form (JSON) ──► interpreter ──┐
   │  one emitter                     ├─ must agree with the real code, bit by bit
   ▼                                  │
 Lean definitions Old and New ────────┘
   │  plus one fixed theorem: for every input, New = Old
   ▼
 the model writes the proof ──► Lean's kernel ──► list of axioms ──► nanoda, a second kernel
```

## One function's night

| Step | Who | What must hold |
| --- | --- | --- |
| scout | code | the function translates, and its Lean version gives the real answers on the test inputs |
| rewrite | model | |
| form | code | only functions, same first line, no name clashes |
| tests | code | old and new give the same bits on the recorded inputs |
| timing | code | old and new timed in turn; the low end of a 95% range is at least 1.10 |
| translation | code | the new version translates, and its Lean version gives the real answers too |
| prove | model | |
| gate | Lean, nanoda | the fixed theorem is proven, with no axioms beyond Lean's three standard ones |
| finish | code | all kept rewrites together pass every test; a patch and a report are written |

A refusal goes back to the model with the reason: a failing input, a timing, a translator message, or Lean's errors and open
goals. There are 4 rewrites and 12 proofs for each function. No proof, no change.

[Omega](https://www.npmjs.com/package/@future-agi/omega-core) runs one workflow for each function (`crew/night.mjs`) and saves a checkpoint after each step. Every
step is one command of the Python side, which writes its result to disk before it returns.

## The theorem

Written by `lean.py` from the two sources, compiled before the model's proof is seen, and never shown to be editable:

```lean
def Statement : Prop :=
  ∀ (F : Type) [NL.Flt F] (E : Ext F) (road_ids : List String) (reports : List (Report F)),
    New.score_by_road E road_ids reports = Old.score_by_road E road_ids reports
```

- `F` is *any* kind of float. The model gets no laws about floats, so it can't prove a rewrite that adds in another order. That is
  right, since such a rewrite changes the last bits.
- `E` holds the outside functions, such as `polyline.encode`, as unknowns. The proof must work whatever they do, as long as the same
  call gives the same answer.
- Both sides give a value or a kind of error: division by zero, index, key, or bad value. The kinds must match too.
- For TypeScript there is a second half: the original never reads past the end of an array, because the adapter doesn't
  model `undefined` arithmetic.

## What the gate refuses

`gate.py` screens the proof text for `sorry`, `axiom`, `native_decide`, `unsafe`, macros, new notation, `#` commands, `import`, `open Lean`,
instances and most options. Then `Check.lean`, which plain code writes, states the theorem once more and uses the proof, so a
proof of something else does not fit. Its axioms are listed and compared with `propext`, `Classical.choice` and `Quot.sound`.
Last, the finished theorem is exported and checked by nanoda, a separate kernel written in Rust. `tests/test_gate.py` tries 13 ways
to cheat on a wrong rewrite.

## What you still have to trust

1. **The translation.** Nothing proves that the Lean code means what the source means. It is tested: on every run with the
   project's inputs, in `tests/test_translation.py` for each language feature, and with odd inputs in `bench/translation_fuzz.py`. The adapters
   refuse anything they don't know. A mistake here would prove the wrong thing, so this is the part to review most carefully.
2. Lean's kernel or nanoda. Both would have to be wrong in the same way.
3. The type hints. The theorem covers inputs that fit them. In Python, an `int` where the hint says `float` counts as the same number.
4. That outside functions depend on their arguments alone.

Not covered: running time, memory and recursion limits, the text of error messages, whether two results share the same
object, and other threads. One example is `Math.min(...xs)`, which fails in JavaScript for very long arrays; the model has no such limit.

## Supported code

Python: `int`, `float`, `bool`, `str`, `None`, lists, tuples, dictionaries, TypedDicts, dataclasses and pydantic models as records;
`for`, `if`, `break`, `continue`, early `return`, comprehensions, f-strings, slices, `enumerate`, `zip`, `range`, `sorted`, `sum`, `min`, `max`, `round`.
TypeScript: numbers, strings, booleans, arrays, tuples, object types, `Map`, `null` and `undefined`; `for...of`, counted `for`, `if`, `map`, `filter`, `flatMap`,
destructuring, spread and `Math` functions.

Not supported: `while`, recursion, classes with methods, closures, exceptions, generators, sets, async code, and values that are
changed in place while they have two names. A function that uses these is reported as not supported.

## Adding a language

Write an adapter that turns source text into the shared form (`ir.py` lists every node), and a worker that runs the real
code (`workers/`). The theorem, the gate, the lemma library, the crew and the report stay as they are.

## Why not only tests, or an SMT solver

Tests miss inputs nobody thought of; see [the A/B results](../bench/ab/RESULTS.md). Z3 was tried first and proved five loops on
integers, but it needs a translator for each kind of loop. In Lean one theorem covers all of them, and the model can add the
lemma it needs. The cost is a slower model step.
