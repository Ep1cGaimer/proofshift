theorem main : Prog.Statement := by
  intro F _ _ _ E segs
  refine ⟨?_, ?_⟩
  · simp [New.nearbyFeatures, Old.nearbyFeatures, Old.feature]
  · unfold Old.nearbyFeatures
    refine bind_ne_undef (mapM_ne_undef _ fun s _ => ?_) fun _ _ => ok_ne_error _ _
    unfold Old.feature
    exact bind_ne_undef (bind_ne_undef (thrown_ne_undef _) fun _ _ => ok_ne_error _ _) fun _ _ => ok_ne_error _ _
