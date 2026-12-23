theorem bound_cap (n : Nat) (b : Int) :
    NL.pyBound n (min b (n : Int)) = NL.pyBound n b := by
  by_cases h : b ≤ (n : Int)
  · rw [show min b (n : Int) = b by omega]
  · have hb : 0 ≤ b := by omega
    have hbn : n ≤ b.toNat := by omega
    rw [show min b (n : Int) = (n : Int) by omega]
    simp [NL.pyBound, hb, Nat.min_eq_right hbn]

theorem slice_cap {α : Type} (xs : List α) (a : Option Int) (b : Int) :
    NL.pySlice xs a (some (min b (NL.len xs))) =
      NL.pySlice xs a (some b) := by
  simp only [NL.pySlice, NL.len, bound_cap]

theorem main : Prog.Statement := by
  intro F _ E name encoded edges_per_chunk
  simp only [New.route_chunks, Old.route_chunks, slice_cap]
