theorem weight_eq (count : Int) :
    (if (1 : Int) < count then count else 1) = max count 1 := by
  by_cases h : (1 : Int) < count
  · rw [if_pos h, max_eq_left (by omega)]
  · rw [if_neg h, max_eq_right (by omega)]

theorem main : Prog.Statement := by
  intro F _ E pieces score_rows
  simp only [New.merge_segments, Old.merge_segments, weight_eq]
