A value that was computed twice is now computed once. Unfolding is enough:

```lean
theorem main : Prog.Statement := by
  intro F _ E xs
  simp [New.f, Old.f, Old.helper]
```

A step that can fail moved out of an inner loop. Split on the inner list, then on the step:

```lean
theorem main : Prog.Statement := by
  intro F _ E outer inner
  unfold New.f Old.f
  cases inner with
  | nil => simp only [len_nil, not_true_eq_false, not_false_eq_true, ite_true, foldlM_nil, ok_bind, pure_eq_ok, foldlM_ok, foldl_append_map, List.nil_append]
  | cons y ys =>
    have h : ¬ (len (y :: ys) = 0) := by have := len_nonneg ys; simp; omega
    simp only [h, not_false_eq_true, not_true_eq_false, ite_false, pure_eq_ok]
    congr 1
    apply foldlM_congr
    intro s x _
    cases hc : Shared.step E x with
    | error e => simp
    | ok c => simp
```

Two loops that keep different states. Say how the states are related and let `foldlM_rel` do the rest:

```lean
  rcases foldlM_rel (fun (s : List A × Int) (t : List A × Int × Int) => t = (s.1, s.2, len s.1)) xs _ _ rfl
      (by intro s t x _ h; subst h; exact .inl ⟨_, _, rfl, rfl, by simp⟩) with ⟨s', t', hs, ht, h⟩ | ⟨e, hs, ht⟩
```

One pass that fills several totals, against one pass for each:

```lean
  exact foldl_project (fun s : F × F => s.1) (fun _ _ => rfl) _ _
```

A TypeScript statement has a second half: the original never reads past the end of an array.
`bind_ne_undef`, `thrown_ne_undef`, `ok_ne_error` and `mapM_ne_undef` build that up piece by piece.

General advice: `simp only [pure_eq_ok, bind_ok_right]` first tidies both sides. Rewrite inside a loop body with
`foldlM_congr`, `foldl_congr` or `mapM_congr`, which give you one pass to compare. `congr 1` and `funext` help to
line two sides up. `rfl` often closes a goal that looks different only because of `let`.
