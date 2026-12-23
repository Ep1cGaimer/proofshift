theorem weight_eq (count : Int) :
    (if (1 : Int) < count then count else 1) = max count 1 := by
  split <;> omega

theorem main : Prog.Statement := by
  intro F _ E pieces score_rows
  simp only [New.merge_segments, Old.merge_segments, weight_eq]
