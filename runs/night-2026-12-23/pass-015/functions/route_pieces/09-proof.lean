private theorem fold_map_res {A B S : Type}
    (f : S → B → Res S) (h : A → B) (xs : List A) (s : S) :
    List.foldlM f s (xs.map h) =
      List.foldlM (fun s x => f s (h x)) s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, foldlM_cons]
    apply bind_congr_right
    intro t _
    exact ih t

private theorem get_nat {A : Type} (xs : List A) (n : Nat) :
    pyGet xs (n : Int) =
      match xs[n]? with
      | some x => .ok x
      | none => .error .index := by
  by_cases h : n < xs.length
  · simp [pyGet, pyPos, h]
  · have hn : xs[n]? = none := by simp [h]
    simp [pyGet, pyPos, h, hn]

private theorem get_cons_succ {A : Type} (x : A) (xs : List A)
    (n : Nat) :
    pyGet (x :: xs) ((n : Int) + 1) = pyGet xs (n : Int) := by
  have hn : (n : Int) + 1 = ((n + 1 : Nat) : Int) := by omega
  rw [hn, get_nat, get_nat]
  simp

private theorem get_cons_two {A : Type} (a b : A) (xs : List A)
    (n : Nat) :
    pyGet (a :: b :: xs) ((n : Int) + 1 + 1) =
      pyGet xs (n : Int) := by
  have hn :
      (n : Int) + 1 + 1 = (((n + 1 : Nat) : Int) + 1) := by
    omega
  rw [hn, get_cons_succ]
  have hm : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
  rw [hm, get_cons_succ]

private theorem adjacent_fold {A S : Type}
    (xs : List A) (f : S → A × A → Res S) (s : S) :
    List.foldlM
        (fun s i => do
          let a ← pyGet xs i
          let b ← pyGet xs (i + 1)
          f s (a, b))
        s (pyRange 0 (len xs - 1)) =
      List.foldlM f s (xs.zip (pySlice xs (some 1) none)) := by
  have slice (ys : List A) :
      pySlice ys (some 1) none = ys.drop 1 := by
    cases ys with
    | nil => simp [pySlice, pyBound]
    | cons y ys => simp [pySlice, pyBound]
  have range (ys : List A) :
      pyRange 0 (len ys - 1) =
        (List.range (ys.length - 1)).map (fun n : Nat => (n : Int)) := by
    have h : ((ys.length : Int) - 1).toNat = ys.length - 1 := by omega
    simp [pyRange, len, h]
  have cast_succ (n : Nat) :
      (n.succ : Int) = (n : Int) + 1 := by omega
  simp only [slice, range, fold_map_res]
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => simp [List.foldlM]
    | cons b bs =>
      simp only [List.length_cons, Nat.add_sub_cancel,
        List.range_succ_eq_map, foldlM_cons, fold_map_res,
        List.drop_succ_cons, List.drop_zero, List.zip_cons_cons]
      have h0 : pyGet (a :: b :: bs) ((0 : Nat) : Int) = .ok a := by
        rw [get_nat]
        rfl
      have h1 :
          pyGet (a :: b :: bs) (((0 : Nat) : Int) + 1) = .ok b := by
        rw [get_cons_succ, get_nat]
        rfl
      simp only [h0, h1, ok_bind]
      apply bind_congr_right
      intro t _
      simpa only [cast_succ, get_cons_two, get_cons_succ,
        List.length_cons, Nat.add_sub_cancel,
        List.drop_succ_cons, List.drop_zero] using ih t

private theorem simulate_fold {A S T B : Type}
    (lift : S → T) (xs : List A) (s : S)
    (k : S → Res B) (l : T → Res B)
    {f : S → A → Res S} {g : T → A → Res T}
    (finish : ∀ s, l (lift s) = k s)
    (step : ∀ s x,
      g (lift s) x = (f s x >>= fun t => .ok (lift t))) :
    (List.foldlM g (lift s) xs >>= l) =
      (List.foldlM f s xs >>= k) := by
  induction xs generalizing s with
  | nil => exact finish s
  | cons x xs ih =>
    rw [foldlM_cons, foldlM_cons, step]
    cases h : f s x with
    | error e => rfl
    | ok t =>
      simp only [ok_bind]
      exact ih t

theorem main : Prog.Statement := by
  intro F inst E encoded target_meters
  let step :
      List (Piece F) × Int → (F × F) × (F × F) →
        Res (List (Piece F) × Int) :=
    fun state edge => do
      let start := edge.1
      let end_ := edge.2
      let distance ← Shared.distance_meters E start end_
      let quotient ← pyDiv distance target_meters
      let ceiling ← Flt.toInt "math.ceil" [quotient]
      let subdivisions := max (1 : Int) ceiling
      let ratio ← pyIntDiv 0 subdivisions
      let latitude_delta := Flt.sub end_.1 start.1
      let longitude_delta := Flt.sub end_.2 start.2
      let first :=
        (Flt.add start.1 (Flt.mul latitude_delta ratio),
          Flt.add start.2 (Flt.mul longitude_delta ratio))
      let first_text :=
        Flt.fmt "py:.6f" first.1 ++
          ("," ++ Flt.fmt "py:.6f" first.2)
      let first_wkt :=
        Flt.fmt "py:" first.2 ++ (" " ++ Flt.fmt "py:" first.1)
      let result ← List.foldlM
        (fun (s : F × List (Piece F) × Int × (F × F) × String × String)
            index => do
          let ratio ← pyIntDiv (index + 1) subdivisions
          let second :=
            (Flt.add start.1 (Flt.mul latitude_delta ratio),
              Flt.add start.2 (Flt.mul longitude_delta ratio))
          let route_points := [s.2.2.2.1, second]
          let second_text :=
            Flt.fmt "py:.6f" second.1 ++
              ("," ++ Flt.fmt "py:.6f" second.2)
          let second_wkt :=
            Flt.fmt "py:" second.2 ++
              (" " ++ Flt.fmt "py:" second.1)
          let text ← E.polyline_encode route_points
          let piece : Piece F := {
            ordinal := s.2.2.1
            points := route_points
            wkt := "SRID=4326;LINESTRING(" ++
              (s.2.2.2.2.2 ++ ("," ++ (second_wkt ++ ")")))
            encoded_polyline := text
            segment_hash := E.sha256_hex
              (String.intercalate "|"
                (sortedStr [s.2.2.2.2.1, second_text]))
          }
          pure (ratio, s.2.1 ++ [piece], s.2.2.1 + 1,
            second, second_text, second_wkt))
        (ratio, state.1, state.2, first, first_text, first_wkt)
        (pyRange 0 subdivisions)
      pure (result.2.1, result.2.2.1)
  unfold New.route_pieces Old.route_pieces
  apply bind_congr_right
  intro points _
  change
    (List.foldlM
      (fun state i => do
        let a ← pyGet points i
        let b ← pyGet points (i + 1)
        step state (a, b))
      ([], 0) (pyRange 0 (len points - 1)) >>=
        fun state => pure state.1) = _
  rw [adjacent_fold points step]
  congr 1
  apply foldlM_congr
  intro state edge _
  dsimp [step]
  apply bind_congr_right
  intro distance _
  apply bind_congr_right
  intro quotient _
  apply bind_congr_right
  intro ceiling _
  apply bind_congr_right
  intro initialRatio _
  dsimp
  refine simulate_fold
    (fun s : F × List (Piece F) × Int × (F × F) × String =>
      (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2,
        Flt.fmt "py:" s.2.2.2.1.2 ++
          (" " ++ Flt.fmt "py:" s.2.2.2.1.1)))
    (pyRange 0 (max 1 ceiling))
    (initialRatio, state.1, state.2,
      (Flt.add edge.1.1
          (Flt.mul (Flt.sub edge.2.1 edge.1.1) initialRatio),
        Flt.add edge.1.2
          (Flt.mul (Flt.sub edge.2.2 edge.1.2) initialRatio)),
      Flt.fmt "py:.6f"
          (Flt.add edge.1.1
            (Flt.mul (Flt.sub edge.2.1 edge.1.1) initialRatio)) ++
        ("," ++ Flt.fmt "py:.6f"
          (Flt.add edge.1.2
            (Flt.mul (Flt.sub edge.2.2 edge.1.2) initialRatio))))
    (fun s => .ok (s.2.1, s.2.2.1))
    (fun s => .ok (s.2.1, s.2.2.1))
    ?_ ?_
  · intro s
    rfl
  · intro s index
    dsimp
    cases hd :
        (pyIntDiv (index + 1) (max 1 ceiling) : Res F) with
    | error e =>
      simp [hd]
    | ok ratio =>
      simp only [hd, ok_bind, pure_eq_ok]
      cases he :
          E.polyline_encode
            [s.2.2.2.1,
              (Flt.add edge.1.1
                  (Flt.mul (Flt.sub edge.2.1 edge.1.1) ratio),
                Flt.add edge.1.2
                  (Flt.mul (Flt.sub edge.2.2 edge.1.2) ratio))] with
      | error e =>
        simp [he]
      | ok text =>
        simp [he, String.append_assoc]
