theorem main : Prog.Statement := by
  intro F _ E durations
  simp [New.latency_summary, Old.latency_summary, Old.percentile]
