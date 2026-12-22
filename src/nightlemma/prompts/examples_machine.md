## For C++ and Java

Which lemma fits which change:

- a prefix added up again in every pass, now carried along: `foldlM_running`
- a window or another value that moves by one step per pass: `foldlM_sliding`, and `cAdd_slide` for signed C++ sums
- a search in an inner loop, now a map: `lookups` with `loopStep_lookup` and `foldlM_lookup`, then `loopStep_find` and `first_by`
- totals for each key, now a map: `total_by`
- a loop over positions, now over items: `foldlM_indices`, `foldlM_window` for a part, `foldlM_positions` when the state depends on what came before

A size that fits is just the length. Do this first, then `generalize` the size to a name:

```lean
  have hn : Machine.toInt (Machine.ofInt (len xs) : Int32) = len xs := toInt_len (by decide) hlen
```

`omega` does not look inside `Machine.toInt (a + b)`. Give it the value first, and the bounds of the variables:

```lean
    have bi := i32_bounds i
    have hv : Machine.toInt (i + 1) = Machine.toInt i + 1 := toInt_succ_i32 (by omega)
```

A signed C++ step that worked, and one that must work:

```lean
      have e1 := (cSub_ok_iff.mp h1).2.2
      obtain ⟨c, hc, hv⟩ := cAdd_i32 (a := i) (b := j) (by omega) (by omega)
```

Undefined behaviour in the old code, used up at the end. `h` says that the old loop is `.error .ub`:

```lean
      exact absurd h hub
```

When `rw` says that a `match` is not there although it looks the same, the two were compiled apart. Compare the loops
pass by pass instead, and split on the subject: `refine foldl_congr _ _ fun d x _ => ?_` and `cases dictGet? d k <;> rfl`.
