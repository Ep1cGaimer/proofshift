theorem build {α β γ δ : Type} (segs : α → List β) (D : α → β → Res δ) (mk : α → β → δ → γ) (xs : List α) (acc : List γ) :
    List.foldlM (m := Res) (fun acc x => List.foldlM (m := Res)
        (fun acc s => D x s >>= fun u => .ok (acc ++ [mk x s u])) acc (segs x)) acc xs =
      (List.mapM (m := Res) (fun x => List.mapM (m := Res) (fun s => D x s >>= fun u => .ok (mk x s u)) (segs x)) xs
        >>= fun yss => .ok (acc ++ yss.flatten)) := by
  have inner : ∀ (x : α) (acc : List γ), List.foldlM (m := Res)
      (fun acc s => D x s >>= fun u => .ok (acc ++ [mk x s u])) acc (segs x) =
      (List.mapM (m := Res) (fun s => D x s >>= fun u => .ok (mk x s u)) (segs x) >>= fun ys => .ok (acc ++ ys)) := by
    intro x acc
    rw [← foldlM_append_mapM]
    apply foldlM_congr
    intro s b _
    cases D x b <;> rfl
  induction xs generalizing acc with
  | nil => simp [mapM_nil']
  | cons x xs ih =>
    rw [foldlM_cons, mapM_cons', inner]
    cases List.mapM (m := Res) (fun s => D x s >>= fun u => .ok (mk x s u)) (segs x) with
    | error e => rfl
    | ok ys =>
      simp only [ok_bind]
      rw [ih]
      cases List.mapM (m := Res) (fun x => List.mapM (m := Res) (fun s => D x s >>= fun u => .ok (mk x s u)) (segs x)) xs with
      | error e => rfl
      | ok yss => simp

theorem build' {α β γ δ : Type} (segs : α → List β) (D : α → β → Res δ) (mk : α → β → δ → γ) (xs : List α) :
    List.foldlM (m := Res) (fun acc x => List.foldlM (m := Res)
        (fun acc s => D x s >>= fun u => .ok (acc ++ [mk x s u])) acc (segs x)) [] xs =
      List.flatten <$> List.mapM (m := Res) (fun x => List.mapM (m := Res) (fun s => D x s >>= fun u => .ok (mk x s u)) (segs x)) xs := by
  rw [build]
  cases List.mapM (m := Res) (fun x => List.mapM (m := Res) (fun s => D x s >>= fun u => .ok (mk x s u)) (segs x)) xs <;> simp

theorem map_ne_undef {α β : Type} (f : α → β) {x : Res α} (h : x ≠ .error .undef) : (f <$> x) ≠ .error .undef := by
  cases x with
  | ok a => simp
  | error e => simpa using h

open Prog in
theorem main : Prog.Statement := by
  intro F _ _ _ E routes selectedId
  constructor
  · unfold New.routeFeatures Old.routeFeatures
    simp only [Old.feature, pure_eq_ok, bind_ok_right]
    exact build'
      (fun route : RouteOption F => if ¬((NL.len route.quality_segments) = (0 : Int)) then route.quality_segments else [({ encoded_polyline := route.encoded_polyline, road_quality := none, observation_count := NL.Flt.lit 0, confidence := NL.Flt.lit 0, status := "unknown" } : RoadQualitySegment F)])
      (fun _ segment => NL.thrown (E.polyline_decode segment.encoded_polyline))
      (fun route segment u => ({ type := "Feature", properties := { color := Shared.qualityColor E segment.road_quality, routeId := some route.id, width := if (match selectedId with | some g => decide (g = route.id) | none => false) = true then some (NL.Flt.lit 4619567317775286272) else some (NL.Flt.lit 4616189618054758400) }, geometry := { type := "LineString", coordinates := List.map (fun p => (p.2, p.1)) u } } : LineFeature F))
      routes
  · unfold Old.routeFeatures
    simp only [Old.feature, pure_eq_ok, bind_ok_right]
    apply map_ne_undef
    apply mapM_ne_undef
    intro route _
    apply mapM_ne_undef
    intro segment _
    exact bind_ne_undef (thrown_ne_undef _) fun _ _ => ok_ne_error _ _
