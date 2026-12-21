theorem main : Prog.Statement := by
  intro F _ E pieces roads radius
  unfold New.match_roads Old.match_roads
  simp only [pure_eq_ok, bind_ok_right]
  apply foldlM_congr
  intro s piece _
  cases roads with
  | nil => simp
  | cons r rs =>
    have h : (0 : Int) < len (r :: rs) := by have := len_nonneg rs; simp; omega
    simp only [h, ite_true]
    cases hc : Shared.piece_center E piece with
    | error e => simp [foldlM_cons]
    | ok c =>
      simp only [ok_bind, bind_assoc]
      simp [Old.distance_meters, bind_assoc]
