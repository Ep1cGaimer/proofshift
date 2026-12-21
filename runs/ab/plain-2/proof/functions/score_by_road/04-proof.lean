theorem main : Prog.Statement := by
  intro F _ E road_ids reports
  obtain ⟨out, run, same⟩ := group_by (fun r : Report F => r.road_segment_id) (fun r => r) reports []
  simp only [dictGet?_nil, Option.getD_none, List.nil_append] at same
  simp only [New.score_by_road, Old.score_by_road, pure_eq_ok, bind_ok_right]
  try beta_reduce at run
  trace_state
  rw [run]
  simp only [ok_bind, same]
