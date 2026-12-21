theorem main : Prog.Statement := by
  intro F _ E pieces roads radius
  unfold New.match_roads Old.match_roads
  cases roads with
  | nil =>
    simp only [len_nil, not_true_eq_false, not_false_eq_true, ite_true, foldlM_nil, ok_bind, pure_eq_ok, foldlM_ok, foldl_append_map, List.nil_append]
  | cons y ys =>
    have h : ¬ (len (y :: ys) = 0) := by have := len_nonneg ys; simp; omega
    simp only [h, not_false_eq_true, not_true_eq_false, ite_false, pure_eq_ok, bind_ok_right]
    apply foldlM_congr
    intro s x _
    cases hc : Shared.piece_center E x with
    | error e => simp only [foldlM_cons, error_bind]
    | ok c => simp only [Old.distance_meters, bind_assoc, pure_eq_ok, ok_bind, bind_ok_right]
