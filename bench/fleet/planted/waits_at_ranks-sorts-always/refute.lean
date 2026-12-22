-- With no ranks the original never sorts, so a NaN does no harm. Here it reaches std::sort, which is undefined.
theorem wrong : ¬ Prog.Statement := by
  intro h
  have := h Unit ⟨⟩ [()] [] (by decide) (by decide) (by decide)
  revert this
  decide
