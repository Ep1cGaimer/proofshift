theorem range_loop_aux {α σ : Type} (f : σ → α → σ) (ys : List α) : ∀ (pre : List α) (s : σ),
    List.foldlM (m := Res) (fun s (k : Nat) => jsGet (pre ++ ys) ((0 : Int) + (k : Int)) >>= fun x => .ok (f s x)) s
      (List.range' pre.length ys.length) = .ok (ys.foldl f s) := by
  induction ys with
  | nil => intro pre s; rfl
  | cons y ys ih =>
    intro pre s
    have hg : jsGet (pre ++ y :: ys) ((0 : Int) + ((pre.length : Nat) : Int)) = .ok y := by
      simp [jsGet]
    have h := ih (pre ++ [y]) (f s y)
    simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton] at h
    rw [List.length_cons, List.range'_succ, foldlM_cons, hg, ok_bind, ok_bind, List.foldl_cons]
    exact h

theorem range_loop {α σ : Type} (f : σ → α → σ) (xs : List α) (s : σ) :
    List.foldlM (m := Res) (fun s i => jsGet xs i >>= fun x => .ok (f s x)) s (pyRange 0 (len xs))
      = .ok (xs.foldl f s) := by
  have h := range_loop_aux f xs [] s
  have e : ((len xs - 0).toNat) = xs.length := by simp [len]
  rw [pyRange, e, List.foldlM_map, List.range_eq_range']
  exact h

theorem main : Prog.Statement := by
  intro F _ _ _ E segs
  constructor
  · unfold New.nearbyFeatures Old.nearbyFeatures
    simp only [pure_eq_ok, bind_ok_right]
    have inner : ∀ points : List (F × F),
        List.foldlM (m := Res) (fun (st : List (F × F)) j => jsGet points j >>= fun p => .ok (st ++ [(p.2, p.1)])) [] (pyRange 0 (len points))
          = .ok (points.map (fun p => (p.2, p.1))) := by
      intro points
      rw [range_loop (fun (st : List (F × F)) (p : F × F) => st ++ [(p.2, p.1)]), foldl_append_map]
      rfl
    simp only [inner, ok_bind]
    have outer : ∀ (g : RoadQualitySegment F → Res (LineFeature F)) (xs ys : List (RoadQualitySegment F)) (pre : List (RoadQualitySegment F)) (s : List (LineFeature F)),
        xs = pre ++ ys →
        List.foldlM (m := Res) (fun s (k : Nat) => jsGet xs ((0 : Int) + (k : Int)) >>= fun x => g x >>= fun y => .ok (s ++ [y])) s
          (List.range' pre.length ys.length) = List.foldlM (m := Res) (fun s x => g x >>= fun y => .ok (s ++ [y])) s ys := by
      intro g xs ys
      induction ys with
      | nil => intro pre s _; rfl
      | cons y ys ih =>
        intro pre s h
        have hg : jsGet xs ((0 : Int) + ((pre.length : Nat) : Int)) = .ok y := by
          simp [jsGet, h]
        rw [List.length_cons, List.range'_succ, foldlM_cons, foldlM_cons, hg, ok_bind]
        apply bind_congr_right
        intro a _
        have := ih (pre ++ [y]) a (by simp [h])
        simpa using this
    have e : ((len segs - 0).toNat) = segs.length := by simp [len]
    have key := outer (fun segment => Old.feature E segment none none) segs segs [] [] rfl
    rw [foldlM_append_mapM] at key
    simp only [List.nil_append, bind_ok_right] at key
    rw [← key, pyRange, e, List.foldlM_map, List.range_eq_range']
    apply foldlM_congr
    intro s k _
    apply bind_congr_right
    intro x _
    unfold Old.feature
    cases thrown (E.polyline_decode x.encoded_polyline) <;> rfl
  · unfold Old.nearbyFeatures
    try simp only [pure_eq_ok, bind_ok_right]
    apply mapM_ne_undef
    intro x _
    unfold Old.feature
    exact bind_ne_undef (thrown_ne_undef _) fun _ _ => ok_ne_error _ _
