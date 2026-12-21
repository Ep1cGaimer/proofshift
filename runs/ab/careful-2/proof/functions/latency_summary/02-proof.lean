theorem main : Prog.Statement := by
  intro F _ E durations
  simp only [New.latency_summary, Old.latency_summary, Old.percentile, pure_eq_ok, bind_ok_right, bind_assoc, ok_bind]
