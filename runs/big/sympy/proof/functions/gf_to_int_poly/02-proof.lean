theorem mapM_pure {α β : Type} (g : α → β) (xs : List α) :
    List.mapM (m := Res) (fun x => .ok (g x)) xs = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [mapM_cons', ih]; rfl

theorem main : Prog.Statement := by
  intro F _ E f p s
  have hd : pyFloorDiv p 2 = .ok (Int.fdiv p 2) := by simp [pyFloorDiv]
  have hg : ∀ c, Old.gf_int E c p = .ok (if c ≤ Int.fdiv p 2 then c else c - p) := by
    intro c
    unfold Old.gf_int
    rw [hd]
    simp only [ok_bind, pure_eq_ok]
    split <;> rfl
  unfold New.gf_to_int_poly Old.gf_to_int_poly
  simp only [hd, hg, ok_bind, pure_eq_ok, mapM_pure]
