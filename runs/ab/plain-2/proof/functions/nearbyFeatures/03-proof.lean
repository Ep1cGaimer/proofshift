theorem main : Prog.Statement := by
  intro F _ _ _ E segs
  constructor
  · simp only [New.nearbyFeatures, Old.nearbyFeatures, pure_eq_ok, bind_ok_right]
    refine Eq.trans (foldlM_congr (g := fun out x =>
      Old.feature E x none none >>= fun y => .ok (out ++ [y])) _ _ ?_) ?_
    · intro s x _
      simp only [Old.feature, pure_eq_ok]
      cases NL.thrown (E.polyline_decode x.encoded_polyline) with
      | error e => rfl
      | ok u => simp only [ok_bind, foldl_append_map, List.nil_append] <;> rfl
    · rw [foldlM_append_mapM]
      simp only [List.nil_append, bind_ok_right]
  · simp only [Old.nearbyFeatures, pure_eq_ok, bind_ok_right]
    refine mapM_ne_undef _ fun x _ => ?_
    unfold Old.feature
    exact bind_ne_undef (thrown_ne_undef _) fun _ _ => ok_ne_error _ _
