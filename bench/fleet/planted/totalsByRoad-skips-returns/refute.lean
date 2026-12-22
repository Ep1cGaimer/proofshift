-- A load below zero, such as goods taken back, counts in the original.
theorem wrong : ¬ Prog.Statement := by
  intro h
  have := h Unit ⟨⟩ [⟨0, "a", -1⟩] ["a"] (by decide) (by decide)
  revert this
  decide
