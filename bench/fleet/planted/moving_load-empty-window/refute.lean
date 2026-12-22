-- With a window of 0 the original gives a 0 for every place it fits, also in an empty list.
theorem wrong : ¬ Prog.Statement := by
  intro h
  have := h Unit ⟨⟩ [] 0 (by decide) (by decide)
  revert this
  decide
