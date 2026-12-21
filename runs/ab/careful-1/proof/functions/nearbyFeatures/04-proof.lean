theorem main : Prog.Statement := by
  intro F _ _ _ E segs
  refine ⟨?_, ?_⟩
  · simp [New.nearbyFeatures, Old.nearbyFeatures, Old.feature]
  · unfold Old.nearbyFeatures
    simp only [pure_eq_ok, bind_ok_right]
    refine mapM_ne_undef _ fun s _ => ?_
    unfold Old.feature
    exact bind_ne_undef (thrown_ne_undef _) fun _ _ => ok_ne_error _ _
