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
    simp [pySlice, pyBound]
  simp only [slice]
  have range (ys : List A) :
      pyRange 0 (len ys - 1) =
        (List.range (ys.length - 1)).map (fun n => (n : Int)) := by
    have h : ((ys.length : Int) - 1).toNat = ys.length - 1 := by omega
    simp [pyRange, len, h]
  simp only [range, fold_map_res]
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil =>
      simp [List.foldlM]
    | cons b bs =>
      simp only [List.length_cons, Nat.add_sub_cancel,
        List.range_succ_eq_map, foldlM_cons, fold_map_res,
        List.drop_succ_cons, List.drop_zero, List.zip_cons_cons]
      simp only [get_nat, List.getElem?_cons_zero, ok_bind]
      apply bind_congr_right
      intro t _
      simpa only [Nat.cast_add, Nat.cast_one, get_cons_succ,
        List.length_cons, Nat.add_sub_cancel] using ih t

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
  unfold New.route_pieces Old.route_pieces
  apply bind_congr_right
  intro points _
  rw [adjacent_fold]
  congr 1
  apply foldlM_congr
  intro state edge _
  dsimp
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
    _ _ _ _ ?_ ?_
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
