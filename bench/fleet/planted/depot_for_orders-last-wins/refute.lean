-- Two depots on one road: the original gives the first.
theorem wrong : ¬ Prog.Statement := by
  intro h
  have := h Unit ⟨⟩ [⟨0, 1, 1⟩] [⟨1, ()⟩, ⟨1, ()⟩] (by decide) (by decide) (by decide)
  revert this
  decide
