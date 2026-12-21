theorem feat_eq {F : Type} [NL.Flt F] [NL.JsNum F] (E : Ext F) (s : RoadQualitySegment F) (r : String) (b : Bool) (x y : F) :
    New.lineFeature E s.encoded_polyline s.road_quality r (if b = true then x else y) =
      Old.feature E s (some r) (if b = true then some x else some y) := by
  cases b <;> rfl

theorem pair_fold {α β : Type} (f : List β × List β → α → Res (List β × List β)) (g : α → Res (List β))
    (h : ∀ a x, f (a, a) x = (g x >>= fun ys => .ok (a ++ ys, a ++ ys))) (xs : List α) (a : List β) :
    List.foldlM (m := Res) f (a, a) xs =
      (List.mapM (m := Res) g xs >>= fun yss => .ok (a ++ yss.flatten, a ++ yss.flatten)) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [foldlM_cons, mapM_cons', h]
    cases g x with
    | error e => rfl
    | ok y =>
      simp only [ok_bind, ih]
      cases List.mapM (m := Res) g xs with
      | error e => rfl
      | ok ys => simp

theorem main_fold {α β : Type} (f : List β × List β → α → Res (List β × List β)) (g : α → Res (List β))
    (h : ∀ a x, f (a, a) x = (g x >>= fun ys => .ok (a ++ ys, a ++ ys))) (xs : List α) :
    (List.foldlM (m := Res) f ([], []) xs >>= fun st => .ok st.2) = (List.flatten <$> List.mapM (m := Res) g xs) := by
  rw [pair_fold f g h]
  cases List.mapM (m := Res) g xs with
  | error e => rfl
  | ok ys => simp

theorem flatten_ne {β : Type} (r : Res (List (List β))) (h : r ≠ .error .undef) :
    (List.flatten <$> r) ≠ .error .undef := by
  cases r with
  | ok x => simp
  | error e => simpa using h

theorem main : Prog.Statement := by
  intro F _ _ _ E routes selectedId
  constructor
  · unfold New.routeFeatures Old.routeFeatures
    simp only [pure_eq_ok, bind_ok_right]
    refine main_fold _ _ ?_ routes
    intro a route
    dsimp only
    generalize (match selectedId with | some got => (decide (got = route.id)) | none => false) = b
    by_cases h : len route.quality_segments = 0
    · have e := feat_eq E ⟨route.encoded_polyline, none, Flt.lit 0, Flt.lit 0, "unknown"⟩ route.id b (Flt.lit 4619567317775286272) (Flt.lit 4616189618054758400)
      dsimp only at e
      simp only [h, not_true_eq_false, ite_false, if_false, mapM_cons', mapM_nil', ok_bind, e]
      cases Old.feature E _ (some route.id) _ <;> rfl
    · simp only [h, not_false_eq_true, ite_true, if_true, feat_eq, foldlM_append_mapM]
      cases List.mapM (m := Res) _ route.quality_segments <;> rfl
  · unfold Old.routeFeatures
    simp only [pure_eq_ok, bind_ok_right]
    apply flatten_ne
    apply mapM_ne_undef
    intro route _
    apply mapM_ne_undef
    intro s _
    unfold Old.feature
    exact bind_ne_undef (thrown_ne_undef _) fun _ _ => ok_ne_error _ _
