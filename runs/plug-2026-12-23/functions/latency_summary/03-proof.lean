theorem res_bind_assoc {α β γ : Type} (x : NL.Res α)
    (f : α → NL.Res β) (g : β → NL.Res γ) :
    ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := by
  cases x <;> rfl

theorem main : Prog.Statement := by
  intro F _ E durations
  simp only [New.latency_summary, Old.latency_summary, Old.percentile,
    pure_eq_ok, bind_ok_right, res_bind_assoc]
