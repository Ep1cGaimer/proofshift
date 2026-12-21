theorem slice_min {α : Type} (xs : List α) (a : Option Int) (b : Int) :
    pySlice xs a (some (min b (len xs))) = pySlice xs a (some b) := by
  have h : pyBound xs.length (min b (len xs)) = pyBound xs.length b := by
    unfold pyBound len
    split <;> split <;> omega
  simp only [pySlice, h]

theorem slice_map {α β : Type} (f : α → β) (xs : List α) (a b : Option Int) :
    pySlice (xs.map f) a b = (pySlice xs a b).map f := by
  simp only [pySlice, List.length_map, List.map_take, List.map_drop]

theorem main : Prog.Statement := by
  intro F _ E name encoded edges
  unfold New.route_chunks Old.route_chunks
  apply bind_congr_right
  intro points _
  simp only [pure_eq_ok, bind_ok_right]
  apply bind_congr_right
  intro starts _
  apply foldlM_congr
  intro s x _
  simp only [← Int.add_assoc, slice_min, slice_map]
