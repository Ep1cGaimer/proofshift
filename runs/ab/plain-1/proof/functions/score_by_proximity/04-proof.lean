theorem main : Prog.Statement := by
  intro F _ E pieces reports radius
  simp [New.score_by_proximity, Old.score_by_proximity, Old.distance_meters]
