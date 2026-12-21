theorem count {F : Type} [NL.Flt F] (rows : List (ScoreRow F)) (n : Int) :
    rows.foldl (fun n row => if (0 : Int) < row.observation_count then n + (1 : Int) else n) n =
    (List.map (fun _ => (1 : Int)) (rows.filter fun row =>
      decide ((0 : Int) < (if ¬(row.observation_count = (0 : Int)) then row.observation_count else (0 : Int))))).foldl (· + ·) n := by
  induction rows generalizing n with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : (0 : Int) < x.observation_count
    · have h2 : (0 : Int) < (if ¬(x.observation_count = (0 : Int)) then x.observation_count else (0 : Int)) := by
        split <;> omega
      rw [List.filter_cons_of_pos (by exact decide_eq_true h2), List.foldl_cons, if_pos h, ih]
      rfl
    · have h2 : ¬ (0 : Int) < (if ¬(x.observation_count = (0 : Int)) then x.observation_count else (0 : Int)) := by
        split <;> omega
      rw [List.filter_cons_of_neg (by simpa only [decide_eq_true_eq] using h2), List.foldl_cons, if_neg h, ih]

theorem split_fold {α β γ : Type} (f : List β × List γ → α → List β × List γ) (q : α → Bool) (w : α → β) (p : α → γ)
    (h : ∀ s x, f s x = if q x = true then (s.1 ++ [w x], s.2 ++ [p x]) else s) (xs : List α) (a : List β) (b : List γ) :
    xs.foldl f (a, b) = (a ++ (xs.filter q).map w, b ++ (xs.filter q).map p) := by
  induction xs generalizing a b with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, h]
    by_cases hx : q x = true
    · rw [if_pos hx, ih]; simp [hx]
    · rw [if_neg hx, ih]; simp [hx]

theorem main : Prog.Statement := by
  intro F _ E pieces rows segs
  simp only [New.summarize_quality, Old.summarize_quality]
  rw [split_fold _ (fun s : RoadQualitySegment F => decide (s.status = "observed"))
    (fun s => max s.observation_count (1 : Int))
    (fun s => NL.Flt.mul (match s.road_quality with
      | some g => (if ¬((NL.Flt.eq g (NL.Flt.lit 0 : F)) = true) then g else (NL.Flt.lit 0 : F))
      | none => (NL.Flt.lit 0 : F)) (NL.Flt.ofInt (max s.observation_count (1 : Int)) : F)) ?_, count]
  · simp only [List.nil_append, List.map_id', len_map]
    rfl
  · intro s x
    by_cases hx : x.status = "observed"
    · simp only [hx, decide_true, if_true] <;> rfl
    · simp only [hx, decide_false, if_false, Bool.false_eq_true] <;> rfl
