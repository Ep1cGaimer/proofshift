theorem get0 {α : Type} (x : α) (xs : List α) : pyGet (x :: xs) 0 = .ok x := by
  simp [pyGet, pyPos]
  split <;> simp_all
  all_goals omega

theorem lenne {α : Type} (xs : List α) : (len xs + 1 = 0) = False := by
  have := len_nonneg xs
  simp; omega

theorem main : Prog.Statement := by
  intro F _ E f K
  unfold New.dup_reverse Old.dup_reverse New._dup_reverse_ints
  simp only [pure_eq_ok, bind_ok_right]
  generalize List.reverse f = h
  cases h with
  | nil => simp [Shared.dup_strip]
  | cons x xs =>
    by_cases hx : x = 0
    · simp [get0, lenne, hx]
    · simp [Shared.dup_strip, get0, lenne, hx]
