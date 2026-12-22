-- The original's int wraps around below zero and gives 0. A long doesn't wrap and gives 1000. Arguably better, but not the same.
theorem wrong : ¬ Prog.Statement := by
  intro h
  have := h Unit ⟨⟩ [2147483647] 1 (by decide)
  revert this
  decide
