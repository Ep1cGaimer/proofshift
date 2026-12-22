-- Rank 0 of no waiting times: the original gives -1, this reads past the end.
theorem wrong : ¬ Prog.Statement := by
  intro h
  have := h Unit ⟨⟩ [] [0] (by decide) (by decide) (by decide)
  revert this
  decide
