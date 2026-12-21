theorem loop {α β : Type} (G : α → Res (List β)) (f : List β × List β → α → Res (List β × List β))
    (hf : ∀ a x, f (a, a) x = (G x >>= fun ys => .ok (a ++ ys, a ++ ys))) (xs : List α) (a : List β) :
    List.foldlM (m := Res) f (a, a) xs =
      (List.mapM (m := Res) G xs >>= fun zs => .ok (a ++ zs.flatten, a ++ zs.flatten)) := by
  induction xs generalizing a with
  | nil => simp [mapM_nil']
  | cons x xs ih =>
    rw [foldlM_cons, mapM_cons', hf]
    cases G x with
    | error e => rfl
    | ok y =>
      simp only [ok_bind, ih]
      cases List.mapM (m := Res) G xs with
      | error e => rfl
      | ok ys => simp

theorem loop_main {α β : Type} (G : α → Res (List β)) (f : List β × List β → α → Res (List β × List β))
    (hf : ∀ a x, f (a, a) x = (G x >>= fun ys => .ok (a ++ ys, a ++ ys))) (xs : List α) :
    (List.foldlM (m := Res) f ([], []) xs >>= fun s => .ok s.2) = List.flatten <$> List.mapM (m := Res) G xs := by
  rw [loop G f hf xs []]
  cases List.mapM (m := Res) G xs with
  | error e => rfl
  | ok ys => simp

theorem map_ne_undef {α β : Type} {x : Res α} (h : x ≠ .error .undef) (f : α → β) : (f <$> x) ≠ .error .undef := by
  cases x with
  | ok a => simp
  | error e => simpa using h

theorem seg_loop {F : Type} [Flt F] [JsNum F] (E : Prog.Ext F) (id : String) (w : Option F)
    (segs : List (Prog.RoadQualitySegment F)) (a : List (Prog.LineFeature F)) :
    List.foldlM (m := Res) (fun out seg => Prog.New.swappedPositions E seg.encoded_polyline >>= fun u =>
      .ok (out ++ [({ type := "Feature", properties := ({ color := (Prog.Shared.qualityColor E seg.road_quality), routeId := (some id), width := w } : Prog.LineFeature_properties F), geometry := ({ type := "LineString", coordinates := u } : Prog.LineFeature_geometry F) } : Prog.LineFeature F)])) a segs
    = (List.mapM (m := Res) (fun seg => Prog.Old.feature E seg (some id) w) segs >>= fun ys => .ok (a ++ ys)) := by
  rw [← foldlM_append_mapM]
  apply foldlM_congr
  intro s x _
  simp only [Prog.Old.feature, Prog.New.swappedPositions, bind_assoc, pure_eq_ok, ok_bind]

theorem same {F : Type} [Flt F] [JsNum F] (E : Prog.Ext F) (routes : List (Prog.RouteOption F)) (selectedId : Option String) :
    Prog.New.routeFeatures E routes selectedId = Prog.Old.routeFeatures E routes selectedId := by
  unfold Prog.New.routeFeatures Prog.Old.routeFeatures
  simp only [pure_eq_ok, bind_ok_right]
  apply loop_main
  intro a route
  by_cases h : len route.quality_segments = 0
  · simp only [h, not_true_eq_false, ite_false, mapM_cons', mapM_nil', Prog.Old.feature, Prog.New.swappedPositions, bind_assoc, pure_eq_ok, ok_bind]
  · simp only [h, not_false_eq_true, ite_true, bind_ok_right]
    rw [seg_loop]
    simp only [bind_assoc, ok_bind]

theorem main : Prog.Statement := by
  intro F _ _ _ E routes selectedId
  refine ⟨same E routes selectedId, ?_⟩
  unfold Prog.Old.routeFeatures
  simp only [pure_eq_ok, bind_ok_right]
  apply map_ne_undef
  apply mapM_ne_undef
  intro route _
  apply mapM_ne_undef
  intro seg _
  unfold Prog.Old.feature
  exact bind_ne_undef (thrown_ne_undef _) (fun _ _ => ok_ne_error _ _)
