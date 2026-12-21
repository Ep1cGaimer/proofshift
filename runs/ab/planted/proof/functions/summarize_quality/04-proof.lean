theorem sumInt_cons (x : Int) (xs : List Int) : sumInt (x :: xs) = x + sumInt xs := by
  have h : ∀ (ys : List Int) (a : Int), ys.foldl (· + ·) a = a + ys.foldl (· + ·) 0 := by
    intro ys
    induction ys with
    | nil => intro a; simp
    | cons y ys ih => intro a; simp only [List.foldl_cons]; rw [ih (a + y), ih (0 + y)]; omega
  simp only [sumInt, List.foldl_cons]
  rw [h xs (0 + x)]; omega

theorem count_loop {F : Type} (rows : List (ScoreRow F)) (n : Int) :
    List.foldl (fun n (row : ScoreRow F) => if (0 : Int) < row.observation_count then n + 1 else n) n rows =
      n + sumInt (List.map (fun row => (1 : Int)) (List.filter (fun row : ScoreRow F => (decide ((0 : Int) < (if ¬(row.observation_count = (0 : Int)) then row.observation_count else (0 : Int))))) rows)) := by
  induction rows generalizing n with
  | nil => simp [sumInt]
  | cons r rs ih =>
    have hp : ((0 : Int) < (if ¬(r.observation_count = (0 : Int)) then r.observation_count else (0 : Int))) ↔ 0 < r.observation_count := by
      split <;> omega
    simp only [List.foldl_cons, List.filter_cons, hp]
    rw [ih]
    by_cases h : 0 < r.observation_count
    · simp only [h, if_true, decide_true, List.map_cons, sumInt_cons]; omega
    · simp only [h, if_false, decide_false]; simp

theorem seg_loop {α β : Type} (p : α → Prop) [DecidablePred p] (f : α → β) (w : α → Int) (xs : List α) (vs : List β) (t : Int) :
    List.foldl (fun (st : List β × Int) s => if p s then (st.1 ++ [f s], st.2 + w s) else st) (vs, t) xs =
      (vs ++ List.map f (List.filter (fun s => decide (p s)) xs), t + sumInt (List.map w (List.filter (fun s => decide (p s)) xs))) := by
  induction xs generalizing vs t with
  | nil => simp [sumInt]
  | cons x xs ih =>
    by_cases h : p x
    · simp only [List.foldl_cons, List.filter_cons, h, if_true, decide_true, List.map_cons, sumInt_cons, ih]
      simp; omega
    · simp only [List.foldl_cons, List.filter_cons, h, if_false, decide_false, ih]
      simp

theorem weight_pos {α : Type} (w : α → Int) (hw : ∀ x, 1 ≤ w x) (xs : List α) : len xs ≤ sumInt (List.map w xs) := by
  induction xs with
  | nil => simp [sumInt]
  | cons x xs ih => simp only [List.map_cons, sumInt_cons, len_cons]; have := hw x; omega

theorem main : Prog.Statement := by
  intro F _ E pieces rows qs
  have hw : ∀ n : Int, (if (1 : Int) < n then n else 1) = max n 1 := by intro n; split <;> omega
  have hc := count_loop rows 0
  have hs := seg_loop (fun s : RoadQualitySegment F => s.status = "observed")
    (fun segment => (NL.Flt.mul (match segment.road_quality with | some got'2 => (if ¬((NL.Flt.eq got'2 (NL.Flt.lit 0 : F)) = true) then got'2 else (NL.Flt.lit 0 : F)) | none => (NL.Flt.lit 0 : F)) (NL.Flt.ofInt (max segment.observation_count (1 : Int)) : F)))
    (fun segment => max segment.observation_count 1) qs [] 0
  have hp := weight_pos (fun segment : RoadQualitySegment F => max segment.observation_count 1) (fun x => by omega) (List.filter (fun s => decide (s.status = "observed")) qs)
  have hn := len_nonneg (List.filter (fun s : RoadQualitySegment F => decide (s.status = "observed")) qs)
  have ite_pair : ∀ (c : Prop) [Decidable c] (a b : List F × Int), ((if c then a else b).1, (if c then a else b).2) = if c then a else b := by
    intro c _ a b; split <;> rfl
  simp only [New.summarize_quality, Old.summarize_quality, pure_eq_ok, bind_ok_right, hw, ite_pair, List.map_id_fun', id]
  rw [hc]
  trace_state
  erw [hs]
  simp only [Int.zero_add, List.nil_append]
  by_cases h : len (List.filter (fun s : RoadQualitySegment F => decide (s.status = "observed")) qs) = 0
  · have h' := len_eq_zero.mp h
    simp [h', sumInt]
  · have h2 : 0 < sumInt (List.map (fun segment : RoadQualitySegment F => max segment.observation_count 1) (List.filter (fun s => decide (s.status = "observed")) qs)) := by omega
    simp only [h, h2, not_false_eq_true, if_true]
    rfl
