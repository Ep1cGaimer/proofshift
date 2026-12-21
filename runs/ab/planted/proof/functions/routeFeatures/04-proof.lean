def G {F : Type} [NL.Flt F] [NL.JsNum F] (E : Ext F) (selectedId : Option String) (route : RouteOption F) : Res (List (LineFeature F)) :=
  List.mapM (m := NL.Res) (fun segment => Shared.feature E segment (some route.id)
      (if (match selectedId with | some got'1 => (decide (got'1 = route.id)) | none => false) = true then (some (NL.Flt.lit 4619567317775286272 : F)) else (some (NL.Flt.lit 4616189618054758400 : F))))
    (if ¬((NL.len route.quality_segments) = (0 : Int)) then route.quality_segments else ([({ encoded_polyline := route.encoded_polyline, road_quality := (none : (Option F)), observation_count := (NL.Flt.lit 0 : F), confidence := (NL.Flt.lit 0 : F), status := "unknown" } : RoadQualitySegment F)] : (List (RoadQualitySegment F))))

theorem flat_loop {α β : Type} (g : α → Res (List β)) (xs : List α) (acc : List β) :
    List.foldlM (m := Res) (fun out x => g x >>= fun ys => .ok (out ++ ys)) acc xs =
      ((List.flatten <$> List.mapM (m := Res) g xs) >>= fun ys => .ok (acc ++ ys)) := by
  induction xs generalizing acc with
  | nil => simp [mapM_nil']
  | cons x xs ih =>
    rw [foldlM_cons, mapM_cons']
    cases g x with
    | error e => rfl
    | ok y =>
      simp only [ok_bind, ih]
      cases List.mapM (m := Res) g xs with
      | error e => rfl
      | ok ys => simp

theorem old_eq {F : Type} [NL.Flt F] [NL.JsNum F] (E : Ext F) (routes : List (RouteOption F)) (sel : Option String) :
    Old.routeFeatures E routes sel = List.flatten <$> List.mapM (m := Res) (G E sel) routes := by
  simp only [Old.routeFeatures, pure_eq_ok, bind_ok_right]
  rfl

theorem main : Prog.Statement := by
  intro F _ _ _ E routes sel
  rw [old_eq]
  constructor
  · simp only [New.routeFeatures, pure_eq_ok, bind_ok_right]
    refine Eq.trans (foldlM_congr (g := fun out route => G E sel route >>= fun ys => .ok (out ++ ys)) _ _ ?_) ?_
    · intro out route _
      unfold G
      rw [← foldlM_append_mapM]
      apply foldlM_congr
      intro s x _
      simp only [Shared.feature, bind_assoc, pure_eq_ok, ok_bind]
      try rfl
    · rw [flat_loop]
      simp
  · have h : List.mapM (m := Res) (G E sel) routes ≠ .error .undef := by
      apply mapM_ne_undef
      intro route _
      unfold G
      apply mapM_ne_undef
      intro s _
      unfold Shared.feature
      exact bind_ne_undef (thrown_ne_undef _) fun _ _ => ok_ne_error _ _
    cases hm : List.mapM (m := Res) (G E sel) routes with
    | ok a => simp
    | error e =>
      rw [hm] at h
      intro hc
      apply h
      simpa using hc
