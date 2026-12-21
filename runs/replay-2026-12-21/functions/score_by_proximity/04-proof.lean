theorem main : Prog.Statement := by
  intro F _ E pieces reports radius
  simp only [New.score_by_proximity, Old.score_by_proximity, Old.distance_meters, bind_assoc, pure_eq_ok, ok_bind, bind_ok_right]
