theorem get0 (a : Int) (t : List Int) : pyGet (a :: t) (0 : Int) = .ok a := by
  unfold pyGet pyPos
  rw [if_pos (by omega), if_pos (by simp only [List.length_cons]; omega)]
  rfl

theorem lne (a : Int) (t : List Int) : ¬ (len (a :: t) = (0 : Int)) := by
  simp only [len, List.length_cons]; omega

theorem getk {α : Type} (xs : List α) (k : Nat) (h : k < xs.length) : pyGet xs (k : Int) = .ok xs[k] := by
  have h1 : pyPos xs.length (k : Int) = some k := by
    unfold pyPos
    rw [if_pos (by omega), if_pos (by omega)]
    simp
  simp [pyGet, h1, h]

theorem mapM_snoc {α β : Type} (f : α → Res β) (xs : List α) (y : α) :
    List.mapM (m := Res) f (xs ++ [y]) = (List.mapM (m := Res) f xs >>= fun l => f y >>= fun z => .ok (l ++ [z])) := by
  induction xs with
  | nil =>
    rw [List.nil_append, mapM_cons', mapM_nil']
    cases f y <;> rfl
  | cons x xs ih =>
    rw [List.cons_append, mapM_cons', mapM_cons', ih]
    cases f x with
    | error e => rfl
    | ok a =>
      cases List.mapM (m := Res) f xs with
      | error e => rfl
      | ok l => cases f y <;> rfl

theorem bind_eq_ok {α β : Type} {x : Res α} {f : α → Res β} {b : β} (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => exact absurd h (by simp)
  | ok a => exact ⟨a, rfl, h⟩

theorem main : Prog.Statement := by
  intro F _ E f K
  unfold New.dup_monic New._dup_monic_ints_for0 Old.dup_monic Old.dup_LC Old.dup_exquo_ground
  cases f with
  | nil => simp only [len_nil, not_true_eq_false, not_false_eq_true, if_true, pure_eq_ok, ok_bind]
  | cons a t =>
    simp only [lne, get0, not_true_eq_false, not_false_eq_true, if_false, pure_eq_ok, ok_bind, bind_ok_right]
