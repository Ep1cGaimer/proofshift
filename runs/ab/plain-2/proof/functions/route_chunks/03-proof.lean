theorem slice_map {α β : Type} (f : α → β) (xs : List α) (a b : Option Int) :
    pySlice (xs.map f) a b = (pySlice xs a b).map f := by
  simp [pySlice, List.map_drop, List.map_take]

theorem bound_min (n : Nat) (e : Int) : pyBound n (min e (n : Int)) = pyBound n e := by
  unfold pyBound
  split <;> split <;> omega

theorem slice_min {α : Type} (xs : List α) (a : Option Int) (e : Int) :
    pySlice xs a (some (min e (len xs))) = pySlice xs a (some e) := by
  simp only [pySlice, len, bound_min]

theorem main : Prog.Statement := by
  intro F _ E name encoded edges_per_chunk
  unfold New.route_chunks Old.route_chunks
  simp only [slice_map, slice_min]
