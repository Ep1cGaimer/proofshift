theorem res_bind_assoc {α β γ : Type} (r : NL.Res α)
    (f : α → NL.Res β) (g : β → NL.Res γ) :
    ((r >>= f) >>= g) = (r >>= fun x => f x >>= g) := by
  cases r <;> rfl

theorem main : Prog.Statement := by
  intro F _ E durations
  simp only [New.latency_summary, Old.latency_summary, Old.percentile,
    res_bind_assoc, pure_eq_ok, ok_bind, bind_ok_right]
