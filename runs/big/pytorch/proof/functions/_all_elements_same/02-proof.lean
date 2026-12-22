theorem loop_all (f : Unit → Int → Res (Step Unit Bool)) (c : Int)
    (hf : ∀ s v, f s v = if v = c then .ok (.next ()) else .ok (.ret false)) (vs : List Int) :
    loopStep f () vs = .ok (if List.all vs (fun v => decide (v = c)) = true then .inl () else .inr false) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    by_cases hv : v = c
    · simp [loopStep, hf, hv, ih]
    · simp [loopStep, hf, hv]

theorem main : Prog.Statement := by
  intro F _ E values
  cases values with
  | nil => simp [New._all_elements_same, Old._all_elements_same]
  | cons x xs =>
    have h : ¬ (len (x :: xs) = 0) := by
      have := len_nonneg xs
      simp only [len_cons]
      omega
    have g : pyGet (x :: xs) 0 = .ok x := by simp [pyGet, pyPos]
    unfold New._all_elements_same Old._all_elements_same
    simp only [h, not_false_eq_true, not_true_eq_false, ite_false, g, ok_bind, pure_eq_ok]
    rw [loop_all _ x]
    · cases (List.all (x :: xs) fun v => decide (v = x)) <;> rfl
    · intro _ _
      rfl
