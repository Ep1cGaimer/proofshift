-- (a + b) * d is a * d + b * d for real numbers, not for floats. The proof may not use it, and here is a number system
-- with the same operations where it fails.
instance odd : Flt Int where
  lit _ := 0
  ofInt z := z
  add a b := a + b
  sub a b := a - b
  mul a _ := a + 1
  div a _ := a
  neg a := -a
  abs a := a
  lt a b := a < b
  le a b := a ≤ b
  eq a b := a == b
  intDiv a _ := a
  fn _ _ := 0
  fnR _ _ := .ok 0
  toInt _ _ := .ok 0
  round a _ := a
  fmt _ _ := ""
  sum _ := 0
  sorted xs := xs

theorem wrong : ¬ Prog.Statement := by
  intro h
  have := h Int ⟨⟩ [0] [0, 0] 0 (by decide) (by decide)
  revert this
  decide
