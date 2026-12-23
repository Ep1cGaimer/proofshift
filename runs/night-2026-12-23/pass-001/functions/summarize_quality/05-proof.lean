theorem weight_eq_max (n : Int) :
    (if n < 1 then 1 else n) = max n 1 := by
  split <;> omega

theorem main : Prog.Statement := by
  intro F _ E pieces rows quality_segments
  simp only [New.summarize_quality, Old.summarize_quality, weight_eq_max]
