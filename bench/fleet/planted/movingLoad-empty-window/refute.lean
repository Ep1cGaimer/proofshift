theorem wrong : ¬ Prog.Statement := by
  intro h
  have := h Unit ⟨⟩ [] 0 (by decide)
  revert this
  decide
