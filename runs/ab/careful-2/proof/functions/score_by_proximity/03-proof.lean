theorem foldlM_mapped {α β σ : Type} (f : σ → β → Res σ) (g : α → β) (xs : List α) (s : σ) :
    List.foldlM (m := Res) f s (xs.map g) = List.foldlM (m := Res) (fun s x => f s (g x)) s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, foldlM_cons, foldlM_cons]
    exact bind_congr_right fun a _ => ih a

theorem res_assoc {α β γ : Type} (x : Res α) (f : α → Res β) (g : β → Res γ) :
    ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := by
  cases x <;> rfl

theorem main : Prog.Statement := by
  intro F _ E pieces reports radius
  unfold New.score_by_proximity Old.score_by_proximity
  simp only [foldlM_mapped, Old.distance_meters, res_assoc, pure_eq_ok, ok_bind]
