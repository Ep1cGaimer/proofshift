
## Why these functions are back

They were proven before. Then a fault in the checker's model was found: in `xs[i] = v`, Python works out `v` first and looks at position `i` afterwards, and the model had it the other way round.
That decides which error comes out when both fail. The statement now has the right order, `let u ← VALUE` and then `NL.pyModify xs i (fun _ => pure u)`, and the old proof doesn't fit any more.
The prompt shows the old proof, which counts as your last try, with its first error. Most of it is still good: repair it, don't start over. The functions of one repo share many lemmas, so a repair often
carries over. Your tries are counted from here. If a statement is false now, say so with an input: a change that can't be proven is dropped.
