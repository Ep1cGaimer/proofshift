theorem pair_eta' {α β : Type} (p : α × β) :
    (p.1, p.2) = p := by
  cases p
  rfl

theorem cache_nonempty {α β σ : Type}
    (q : NL.Res β) (k : σ → α → β → NL.Res σ)
    (s : σ) (x : α) (xs : List α) :
    (q >>= fun c =>
      List.foldlM (m := NL.Res) (fun st a => k st a c) s (x :: xs)) =
    List.foldlM (m := NL.Res)
      (fun st a => q >>= fun c => k st a c) s (x :: xs) := by
  cases q with
  | error e => simp [NL.foldlM_cons]
  | ok c => simp only [NL.ok_bind]

theorem main : Prog.Statement := by
  intro F _ E pieces roads radius
  unfold New.match_roads Old.match_roads
  simp only [NL.pure_eq_ok, NL.bind_ok_right]
  apply NL.foldlM_congr
  intro matched piece _
  cases roads with
  | nil => simp
  | cons road rest =>
    simp only [NL.len_eq_zero, List.cons_ne_nil,
      not_false_eq_true, ite_true]
    simpa only [NL.pure_eq_ok, pair_eta', NL.bind_ok_right] using
      congrArg
        (fun r : NL.Res (F × String) =>
          r >>= fun st => Except.ok (matched ++ [st.2]))
        (cache_nonempty
          (Shared.piece_center E piece)
          (fun (st : F × String) (r : Road F) center => do
            let distance ← Shared.distance_meters E
              (r.latitude, r.longitude) center
            pure (if NL.Flt.lt distance st.1 = true
              then (distance, r.segment_id)
              else (st.1, st.2)))
          (radius, "") road rest)
