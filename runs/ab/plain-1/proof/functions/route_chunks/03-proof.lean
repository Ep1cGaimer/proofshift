theorem slice_map {α β : Type} (f : α → β) (xs : List α) (a b : Option Int) :
    pySlice (xs.map f) a b = (pySlice xs a b).map f := by
  unfold pySlice
  rw [List.length_map, List.map_drop, List.map_take]

theorem main : Prog.Statement := by
  intro F _ E name encoded k
  unfold New.route_chunks Old.route_chunks
  simp only [slice_map]
