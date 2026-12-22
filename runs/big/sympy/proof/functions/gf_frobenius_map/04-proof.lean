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

theorem mapM_ok' {α β : Type} (f : α → β) (xs : List α) :
    List.mapM (m := Res) (fun x => (.ok (f x) : Res β)) xs = .ok (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [mapM_cons', ih]; rfl

theorem fmod_in (u v p : Int) : Int.fmod (u + Int.fmod v p) p = Int.fmod (u + v) p := by
  have h : u + Int.fmod v p = (u + v) + p * (-(Int.fdiv v p)) := by
    rw [Int.fmod_def, Int.mul_neg]; omega
  first
    | (rw [h]; exact Int.add_mul_fmod_self_left _ _ _)
    | (rw [h, Int.mul_comm p]; exact Int.add_mul_fmod_self_right _ _ _)
    | (rw [h, Int.mul_comm p]; exact Int.add_mul_fmod_self)
    | simp

theorem zip_mod (a p : Int) (xs ys : List Int) :
    List.map (fun q : Int × Int => Int.fmod (q.1 + a * q.2) p) (List.zip xs ys)
      = List.map (fun q : Int × Int => Int.fmod (q.1 + q.2) p) (List.zip xs (List.map (fun y => Int.fmod (a * y) p) ys)) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys => simp only [List.zip_cons_cons, List.map_cons, ih, fmod_in]

theorem add_mul_eq {F : Type} [NL.Flt F] (E : Ext F) (f g : List Int) (a p : Int) (K : Unit) :
    New._gf_add_mul_ground E f g a p K = (Shared.gf_mul_ground E g a p K >>= fun v => Shared.gf_add E f v p K) := by
  unfold New._gf_add_mul_ground
  simp only [pure_eq_ok, bind_ok_right]
  by_cases h : ¬(a = 0) ∧ len f = len g
  · rw [if_pos h]
    obtain ⟨ha, hl⟩ := h
    cases f with
    | nil =>
      have : g = [] := len_eq_zero.mp hl.symm
      subst this
      simp [Shared.gf_strip, Shared.gf_mul_ground, Shared.gf_add, ha]
    | cons x f =>
      cases g with
      | nil => exact absurd hl (lne x f)
      | cons y g =>
        by_cases hp : p = 0
        · subst hp
          simp only [Shared.gf_mul_ground, ha, not_false_eq_true, not_true_eq_false, if_false, pyMod, if_true, List.zip_cons_cons,
            mapM_cons', error_bind, pure_eq_ok, bind_ok_right]
        · have hm : Shared.gf_mul_ground E (y :: g) a p K = .ok (List.map (fun y => Int.fmod (a * y) p) (y :: g)) := by
            simp only [Shared.gf_mul_ground, ha, not_false_eq_true, not_true_eq_false, if_false, pyMod, hp, mapM_ok',
              pure_eq_ok, bind_ok_right]
          have hl' : len (x :: f) - 1 = len (List.map (fun y => Int.fmod (a * y) p) (y :: g)) - 1 := by rw [len_map]; omega
          have hn : ¬ (len (List.map (fun y => Int.fmod (a * y) p) (y :: g)) = 0) := by rw [len_map]; exact lne y g
          rw [hm, ok_bind]
          have z := zip_mod a p (x :: f) (y :: g)
          generalize List.map (fun y => Int.fmod (a * y) p) (y :: g) = v at *
          unfold Shared.gf_add
          simp only [lne, hn, Shared.gf_degree, hl', not_false_eq_true, not_true_eq_false, if_false, if_true, pyMod, hp, mapM_ok',
            pure_eq_ok, bind_ok_right, ok_bind, z]
  · rw [if_neg h]

theorem main : Prog.Statement := by
  intro F _ E f g b p K
  unfold New.gf_frobenius_map Old.gf_frobenius_map
  by_cases h : len g ≤ len f
  · have h' : len g - 1 ≤ len f - 1 := by omega
    simp only [Shared.gf_degree, h, h', if_true, pure_eq_ok, bind_ok_right, add_mul_eq]
  · have h' : ¬ (len g - 1 ≤ len f - 1) := by omega
    simp only [Shared.gf_degree, h, h', if_false, pure_eq_ok, bind_ok_right, ok_bind, add_mul_eq]
