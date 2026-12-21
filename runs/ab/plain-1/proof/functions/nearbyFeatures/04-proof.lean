theorem main : Prog.Statement := by
  intro F _ _ _ E xs
  have h : New.nearbyFeatures E xs
      = List.foldlM (m := NL.Res) (fun out seg => Old.feature E seg none none >>= fun y => .ok (out ++ [y])) [] xs := by
    unfold New.nearbyFeatures
    simp only [pure_eq_ok, bind_ok_right, foldl_append_map, List.nil_append]
    apply foldlM_congr
    intro s x _
    unfold Old.feature
    cases NL.thrown (E.polyline_decode x.encoded_polyline) with
    | error e => rfl
    | ok u => rfl
  have h' : Old.nearbyFeatures E xs = List.mapM (m := NL.Res) (fun seg => Old.feature E seg none none) xs := by
    unfold Old.nearbyFeatures
    simp only [pure_eq_ok, bind_ok_right]
  constructor
  · rw [h, h', foldlM_append_mapM]
    simp only [List.nil_append, bind_ok_right]
  · rw [h']
    refine mapM_ne_undef _ fun s _ => ?_
    unfold Old.feature
    exact bind_ne_undef (thrown_ne_undef _) fun _ _ => ok_ne_error _ _
