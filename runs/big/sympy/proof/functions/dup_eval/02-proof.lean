theorem main : Prog.Statement := by
  intro F _ E f a K
  unfold New.dup_eval New._dup_eval_ints Old.dup_eval Old.dup_TC
  by_cases ha : a = 0
  · subst ha
    by_cases hf : len f = 0
    · simp [hf]
    · simp [hf]
  · by_cases h1 : a = 1
    · subst h1
      simp [sumInt]
    · simp [ha, h1]
