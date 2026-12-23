theorem weight_eq_max (n : Int) :
    (if n < 1 then 1 else n) = max n 1 := by
  by_cases h : n < 1
  · rw [if_pos h, max_eq_right (by omega)]
  · rw [if_neg h, max_eq_left (by omega)]

theorem main : Prog.Statement := by
  intro F _ E pieces rows quality_segments
  simp only [New.summarize_quality, Old.summarize_quality, weight_eq_max]
