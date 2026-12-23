theorem res_bind_assoc {α β γ : Type} (x : NL.Res α)
    (f : α → NL.Res β) (g : β → NL.Res γ) :
    ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := by
  cases x <;> rfl

theorem main : Prog.Statement := by
  intro F _ E pieces roads radius
  simp only [New.match_roads, Old.match_roads, Old.distance_meters,
    res_bind_assoc, pure_eq_ok, ok_bind]
