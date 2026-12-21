theorem fmap_ne {α β : Type} {x : Res α} (f : α → β) (h : x ≠ .error .undef) : (f <$> x) ≠ .error .undef := by
  cases x with
  | error e =>
    intro h'
    apply h
    have h2 : (Except.error e : Res β) = .error .undef := h'
    injection h2 with h3
    rw [h3]
  | ok a => exact ok_ne_error _ _

theorem main : Prog.Statement := by
  intro F _ _ _ E routes selectedId
  constructor
  · rfl
  · unfold Old.routeFeatures
    simp only [pure_eq_ok, bind_ok_right]
    refine fmap_ne _ (mapM_ne_undef _ ?_)
    intro r _
    refine mapM_ne_undef _ ?_
    intro s _
    exact bind_ne_undef (thrown_ne_undef _) (fun _ _ => ok_ne_error _ _)
