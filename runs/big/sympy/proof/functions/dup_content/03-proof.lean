theorem main : Prog.Statement := by
  intro F _ E f K
  unfold New.dup_content New._dup_content_ints Old.dup_content
  cases f with
  | nil => rfl
  | cons x xs =>
    have hl : ¬ (len (x :: xs) = 0) := by have := len_nonneg xs; rw [len_cons]; omega
    rw [if_neg (fun h => h hl)]
    exact bind_ok_right _
