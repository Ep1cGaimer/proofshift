theorem fold_abs (xs : List Int) : ∀ (s a b : Int), s = max a (-b) →
    (List.map (fun coeff : Int => (Int.natAbs coeff : Int)) xs).foldl max s = max (xs.foldl max a) (-(xs.foldl min b)) := by
  induction xs with
  | nil => intro s a b h; simpa using h
  | cons x xs ih =>
    intro s a b h
    simp only [List.map_cons, List.foldl_cons]
    apply ih
    omega

theorem main : Prog.Statement := by
  intro F _ E f K
  cases f with
  | nil => simp [New.dup_max_norm, New._dup_max_norm_ints, Old.dup_max_norm, len]
  | cons x xs =>
    have h : ¬ (len (x :: xs) = 0) := by have := len_nonneg xs; simp; omega
    simp only [New.dup_max_norm, New._dup_max_norm_ints, Old.dup_max_norm, Old.dup_abs, h, not_false_eq_true, not_true_eq_false, ite_false,
      pyMaxInts, pyMinInts, List.map_cons, ok_bind, pure_eq_ok]
    rw [fold_abs xs _ x x (by omega)]
