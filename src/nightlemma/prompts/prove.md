Prove in Lean 4 that a rewrite gives exactly the same result as the original on every input.

The statement below was written by a program from the two versions. You can't change it. Floats have no
laws at all here: the only fact you have about them is that equal inputs give equal outputs. That is
enough, because an honest speedup does the same float operations in the same order.
{notes}
## What to write

One code block with `theorem main : Prog.Statement := by ...` and any lemmas you need above it.
It is placed after `import Stmt`, `open NL Prog` and `namespace Proof`.
Not allowed: `sorry`, new axioms, `native_decide`, `unsafe`, new notation or macros, `import`, `open Lean`.
Put `trace_state` in a proof to see the goal at that point; it comes back with the errors.

## The rewrite

```{fence}
{rewrite}
```

## The statement (from Stmt.lean)

```lean
{statement}
```

## The core language and the lemma library

Everything in namespace `NL`. These lemmas are already proven and you can use them.

```lean
{library}
```

## Worked examples from other programs

{examples}
{feedback}
Answer with one code block that holds the proof, and nothing after it.
If the rewrite turns out to be wrong for some input, answer with a corrected {language} function in a
```{fence} block instead, under the same rules as before.
