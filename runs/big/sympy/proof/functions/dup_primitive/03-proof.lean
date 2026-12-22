theorem main : Prog.Statement := by
  intro F _ E f K
  unfold New.dup_primitive New._dup_primitive_ints Old.dup_primitive Old.dup_content
  refine Eq.trans (bind_ok_right _) ?_
  cases f with
  | nil => rfl
  | cons x xs =>
    have hl : ¬ (len (x :: xs) = 0) := by have := len_nonneg xs; rw [len_cons]; omega
    simp only [if_neg (fun h : ¬¬(len (x :: xs) = 0) => h hl), pure_eq_ok]
    generalize loopStep (ρ := Empty) _ _ _ = r
    cases r with
    | error e => rfl
    | ok s =>
      cases s with
      | inl c => rfl
      | inr r => exact nomatch r
