-- 2147483647 + 0 and 0 + 1 both fit in an int. Adding the 1 before taking 2147483647 off doesn't.
theorem wrong : ¬ Prog.Statement := by
  intro h
  have := h Unit ⟨⟩ [2147483647, 0, 1] 2 (by decide) (by decide)
  revert this
  decide
