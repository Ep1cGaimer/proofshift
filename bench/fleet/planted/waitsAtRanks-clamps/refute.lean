-- Rank 1 of one waiting time throws in the original.
theorem wrong : ¬ Prog.Statement := by
  intro h
  have := h Unit ⟨⟩ [()] [1] (by decide) (by decide)
  revert this
  decide
