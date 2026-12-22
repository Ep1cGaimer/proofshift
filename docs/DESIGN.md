# How Night Lemma works

Goal: let an AI speed up code all night without anyone having to trust it. A model may write anything it likes. Only plain
code and a proof kernel decide what is kept.

```
 source (Python, TypeScript, C++, Java)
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
| timing | code | old and new timed in turn on the larger inputs; faster beyond the noise, by the low end of a 95% range |
| fronts | code | not slower and no more memory at any point of a grid from empty to large ([below](#no-compromises)) |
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
- For Java, `int` and `long` are Lean's `Int32` and `Int64`, which wrap around the same way. The statement may assume that lists have at most
  2147483647 items, because Java can't hold more. `NullPointerException` is one more kind of error.
- For C++ the statement is `Old … ≠ .error .ub → New … = Old …`. Signed arithmetic goes through `cAdd` and the like (`Machine.lean`), which give the exact
  result or `.error .ub`. So on every input where the old code has no undefined behaviour, the new code gives the same answer and has none
  either. Where the old code has some, the C++ standard promises nothing, and neither does the theorem.

## No compromises

A faster function that needs more memory, or that is slower on tiny inputs, is a trade. Any agent can make those. So a change must be better or equal on every front (`fronts.py`):

- **Speed:** on a grid of up to 48 inputs (empty, tiny, small, large, one long and one short, wide and tall, other argument values), old and new are timed in turn. A point where the new one looks slower is timed twice more in fresh processes, and one that looks slower all three
  times refuses the change. The noise limit of 1% was set by timing every function against a copy of itself.
- **Memory:** on the same grid, one call may not need more at its peak. Python and C++ give an exact count. V8 and Java don't give a peak, so there it is everything that one call allocates.
- **What stays:** no caches, tables, default values that hold data or long literals. For Python it is also measured what is left after all calls.

The model is told which front failed, on which inputs and by how much. **These are measurements on one machine, not proofs.** What Lean proves is that the results are the same. A size between two points, another machine or another Python version can still differ.
`--allow-trades` brings the old rule back, which asks for 10% on the larger inputs and nothing else. The recorded runs were made with it. The rule and its first results are in [bench/fronts](../bench/fronts/RESULTS.md).

## What the gate refuses

`gate.py` screens the proof text for `sorry`, `axiom`, `native_decide`, `unsafe`, macros, new notation, `#` commands, `import`, `open Lean`,
instances and most options. Then `Check.lean`, which plain code writes, states the theorem once more and uses the proof, so a
proof of something else does not fit. Its axioms are listed and compared with `propext`, `Classical.choice` and `Quot.sound`.
Last, the finished theorem is exported and checked by nanoda, a separate kernel written in Rust. `tests/test_gate.py` tries 13 ways
to cheat on a wrong rewrite.

## Functions that are off limits

A proof is about what a function returns. That isn't enough when something reads the function's code. `readers.py` looks for that before anything else is tried:

1. It starts from a fixed list of readers, such as `inspect.getsource`, `dis.dis`, `torch.jit.script`, `torch.compile` and `numba.njit`.
2. A function of the repo that hands one of its own parameters to a reader is a reader too, and so on.
3. Whatever is handed to a reader is off limits. When the reader is a compiler, so is every function that this one calls.

A rewrite of such a function is refused with the reason, whatever the tests and Lean say, and a run doesn't even start on it.

**This is a plain scan and not a proof.** It misses readers that aren't on the list, functions that are looked up by name at run time or kept in an object first, methods,
and code outside the package, tests included. It lists the calls it could not follow (154 in PyTorch, 2 in SymPy). It covers Python only. And it is blunt: it also refuses changes that would do no harm.

## What you still have to trust

1. **The translation.** Nothing proves that the Lean code means what the source means. It is tested: on every run with the
   project's inputs, in `tests/test_translation.py` and `tests/test_compiled.py` for each language feature, and with odd inputs in `bench/translation_fuzz.py` and
   `bench/fleet/fuzz.py`. The adapters
   refuse anything they don't know. A mistake here would prove the wrong thing, so this is the part to review most carefully.
2. Lean's kernel or nanoda. Both would have to be wrong in the same way.
3. The type hints. The theorem covers inputs that fit them. In Python, an `int` where the hint says `float` counts as the same number.
4. That outside functions depend on their arguments alone.
5. For C++: 64-bit Linux, where `long` has 64 bits, and a compiler that keeps to the standard. A build with `-ffast-math`, or one that fuses a
   multiplication and an addition, can give other last bits than the model.

Not covered: running time, memory and recursion limits, the text of error messages, whether two results share the same
object, other threads, and a program that reads the code itself in a way the scan above doesn't find. In a big repo, one kind of sharing is checked separately: the new version may not hand back
a list or dictionary that the caller passed in when the original gives a copy. The last gap was found the hard way: on PyTorch a proven change did harm, because TorchScript compiles that file and
could not look through the new code. The scan now refuses it ([the case](../bench/big/RESULTS.md#the-change-that-passed-every-test-and-is-harmful)). One example is `Math.min(...xs)`, which fails in JavaScript for very long arrays; the model has no such limit.

## Supported code

Python: `int`, `float`, `bool`, `str`, `None`, lists, tuples, dictionaries, TypedDicts, dataclasses and pydantic models as records;
`for`, `if`, `break`, `continue`, early `return`, comprehensions, f-strings, slices, `enumerate`, `zip`, `range`, `sorted`, `sum`, `min`, `max`, `round`.
TypeScript: numbers, strings, booleans, arrays, tuples, object types, `Map`, `null` and `undefined`; `for...of`, counted `for`, `if`, `map`, `filter`, `flatMap`,
destructuring, spread and `Math` functions.

**C++** (one namespace, standard headers, C++20): `int`, `long`, `unsigned`, `size_t` and the fixed-width names of 32 and 64 bits, `double`, `bool`, `std::string`,
`std::vector`, `std::optional`, `std::pair`, `std::tuple`, plain structs; `std::map` and `std::unordered_map` as local lookup tables; counted `for` up or down by one, `for` over a
vector, `if` with an initializer, `break`, `continue`, early `return`, `throw` of the common standard exceptions; references to a part of a local variable while nothing
else touches it; `std::sort`, `std::fill`, `min`, `max`, `abs`, `to_string` and the functions of `<cmath>`.
Not in C++: pointers, `new`, templates, lambdas, member functions, `T&` parameters, `static` variables, macros, `float`, `char`, 8 and 16 bit numbers, looping over a map, other algorithms
such as `std::accumulate`, and expressions whose result depends on an order that C++ leaves open.

**Java** (static methods): `int`, `long`, `double`, `boolean`, `String`, their boxes with `null`, arrays, `List`, `Map` with `HashMap` and `LinkedHashMap`, plain records;
the same loops; `throw` of the common unchecked exceptions; `Arrays.sort`, `Collections.sort`, `Arrays.fill`, `Math`, and the map calls `get`, `put`, `getOrDefault`, `containsKey`, `merge` with `sum`
and `computeIfAbsent` with a new list.
Not in Java: instance methods, streams and other lambdas, generics of your own, `switch`, `try`, `char`, `float`, `Set`, `StringBuilder`, string methods other than `equals`, `==` between objects,
looping over a `HashMap`, and objects that are changed while they have two names.

In both, a loop must look like `i < n`: with `i <= n` it never ends when `n` is the largest number, and the adapter says to write `i < n + 1`. Outside functions other than the
mathematical ones can't be declared yet.

**Big Python repos** (`repo.py`, tried on SymPy and PyTorch). The functions there have few usable type hints, so the types come from what the repo's own tests pass to them, and names are followed
across files. This mode is used by `bench/big/`; the overnight crew still works on a listed set of functions. The Python adapter also reads `while`, recursion of one function, `for`/`else`, `raise`, defaults and keywords, `pop`, `insert`, `sort`,
`reverse`, `any`, `all`, `map`, `divmod`, powers and shifts. A `while` loop that never ends counts as an outcome of its own. In SymPy's polynomial code the theorem covers whole-number coefficients, and other rings keep the original.
Most functions of both repos stay out of reach, because they work on symbolic expressions or tensors.

**Bytes and other additions to the big-repo mode** (tried on pypdf). `bytes` and `bytearray` are lists of Lean's `UInt8`, and storing a number outside 0 to 255 is a `ValueError`. `& | ^ ~` work on whole numbers of any size. A few things are declared by hand for a project, in
its `setup.py`, and they are part of what you have to trust: outside objects with the fields that count, functions that only write a warning, and values that never occur in a call (`given`). A warning is part of the answer, so a rewrite must write the same ones; when a call ends in an error, warnings before
it are not compared. An assumption made with `given` stands in the Lean statement and in its comment.

Not supported in any language: classes with methods, closures, exceptions, generators, sets, async code, and values that are
changed in place while they have two names. A function that uses these is reported as not supported.

## Adding a language

Write an adapter that turns source text into the shared form (`ir.py` lists every node), and a worker that runs the real
code. The theorem, the gate, the lemma library, the crew and the report stay as they are.

C++ and Java share most of theirs. A front end asks the language's own compiler for the syntax tree with every type worked out
(`adapters/cpp.py` with clang, `adapters/java/Tree.java` with javac) and turns it into one small tree. `adapters/typed.py` turns that into the shared form, and
decides overflow, bad positions, evaluation order and second names in one place. Another language with fixed types would need a front end and a worker.

The C++ worker compiles every version twice. The checked build stops at undefined behaviour (`-fsanitize`, `_GLIBCXX_ASSERTIONS`) and reports it. The fast build (`-O2`) is timed and must
give the same answers. Two cases escape the checked build: a NaN handed to `std::sort`, which the model calls undefined, and lack of memory.

## Why not only tests, or an SMT solver

Tests miss inputs nobody thought of; see [the A/B results](../bench/ab/RESULTS.md). Z3 was tried first and proved five loops on
integers, but it needs a translator for each kind of loop. In Lean one theorem covers all of them, and the model can add the
lemma it needs. The cost is a slower model step.
