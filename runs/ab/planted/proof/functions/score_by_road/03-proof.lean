theorem main : Prog.Statement := by
  intro F _ E road_ids reports
  obtain ⟨out, run, same⟩ := group_by (fun r : Report F => r.road_segment_id) (fun r => r) reports ([] : Dict String (List (Report F)))
  have hm : ∀ k, (dictGet? out k).getD [] = List.map (fun report => report) (List.filter (fun report => (decide (report.road_segment_id = k))) reports) := fun k => same k
  simp only [New.score_by_road, Old.score_by_road, pure_eq_ok, bind_ok_right]
  rw [run]
  simp only [ok_bind, hm]
