theorem count_loop {α : Type} (g : α → Int) (xs : List α) (n : Int) :
    xs.foldl (fun (s : Int) r => if (¬(g r = 0)) ∧ ((1 : Int) ≤ g r) then s + 1 else s) n
      = (List.map (fun _ => (1 : Int)) (List.filter (fun r => decide ((0 : Int) < (if ¬(g r = 0) then g r else 0))) xs)).foldl (· + ·) n := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    by_cases h : (0 : Int) < g x
    · have h1 : ¬ (g x = 0) := by omega
      have h2 : (1 : Int) ≤ g x := by omega
      simp [h, h1, h2]
    · by_cases h0 : g x = 0
      · simp [h0]
      · have h2 : ¬ (1 : Int) ≤ g x := by omega
        simp [h, h0, h2]

theorem prod_loop {α F : Type} (p : α → Prop) [DecidablePred p] (w : α → Int) (v : α → Int → F) (xs : List α) (ps : List F) (n : Int) :
    xs.foldl (fun (s : List F × Int) x =>
        if p x then (s.1 ++ [v x (if w x < 1 then 1 else w x)], s.2 + (if w x < 1 then 1 else w x)) else (s.1, s.2)) (ps, n)
      = (ps ++ (xs.filter (fun x => decide (p x))).map (fun x => v x (max (w x) 1)),
         ((xs.filter (fun x => decide (p x))).map (fun x => max (w x) 1)).foldl (· + ·) n) := by
  induction xs generalizing ps n with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons]
    have hm : (if w x < 1 then 1 else w x) = max (w x) 1 := by split <;> omega
    by_cases h : p x
    · simp only [h, if_true, hm, ih]
      simp [h]
    · simp only [h, if_false, ih]
      simp [h]

def fin {F : Type} [NL.Flt F] (pieces : List (Piece F)) (c : Int) (st : List F × Int) : NL.Res (QualitySummary F) :=
  NL.pyIntDiv c (NL.len pieces) >>= fun cov =>
  (if ¬((NL.len st.1) = (0 : Int)) then (NL.pyDiv (NL.Flt.sum st.1) (NL.Flt.ofInt st.2 : F) >>= fun q => pure q)
    else (pure (NL.Flt.lit 4632233691727265792 : F) : NL.Res F)) >>= fun q =>
  pure ({ quality := q, coverage := cov } : QualitySummary F)

def val {F : Type} [NL.Flt F] (s : RoadQualitySegment F) (w : Int) : F :=
  NL.Flt.mul (match s.road_quality with
    | some g => (if ¬((NL.Flt.eq g (NL.Flt.lit 0 : F)) = true) then g else (NL.Flt.lit 0 : F))
    | none => (NL.Flt.lit 0 : F)) (NL.Flt.ofInt w : F)

theorem main : Prog.Statement := by
  intro F _ E pieces rows qs
  have h1 := count_loop (fun r : ScoreRow F => r.observation_count) rows 0
  have h2 := prod_loop (fun s : RoadQualitySegment F => s.status = "observed") (fun s => s.observation_count) val qs [] 0
  have hN : New.summarize_quality E pieces rows qs = fin pieces
      (rows.foldl (fun (s : Int) r => if (¬(r.observation_count = 0)) ∧ ((1 : Int) ≤ r.observation_count) then s + 1 else s) 0)
      (qs.foldl (fun (s : List F × Int) x =>
        if x.status = "observed" then (s.1 ++ [val x (if x.observation_count < 1 then 1 else x.observation_count)], s.2 + (if x.observation_count < 1 then 1 else x.observation_count)) else (s.1, s.2)) ([], 0)) := rfl
  dsimp only at h1 h2
  rw [hN, h1, h2]
  unfold Old.summarize_quality
  simp only [List.nil_append, List.map_id', len_map, NL.sumInt, fin]
  rfl
