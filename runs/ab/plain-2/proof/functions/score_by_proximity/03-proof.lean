theorem main : Prog.Statement := by
  intro F _ E pieces reports radius
  unfold New.score_by_proximity Old.score_by_proximity
  simp only [Old.distance_meters, pure_eq_ok, bind_ok_right, ok_bind, bind_assoc]
