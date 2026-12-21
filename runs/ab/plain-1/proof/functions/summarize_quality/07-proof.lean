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

theorem prod_loop2 {α F : Type} [NL.Flt F] (p : α → Prop) [DecidablePred p] (w : α → Int) (v : α → F) (xs : List α) (ps : List F) (n : Int) :
    xs.foldl (fun (s : List F × Int) x =>
        ((if p x then (s.1 ++ [NL.Flt.mul (v x) (NL.Flt.ofInt (if w x < 1 then 1 else w x))], s.2 + (if w x < 1 then 1 else w x)) else (s.1, s.2)).1,
         (if p x then (s.1 ++ [NL.Flt.mul (v x) (NL.Flt.ofInt (if w x < 1 then 1 else w x))], s.2 + (if w x < 1 then 1 else w x)) else (s.1, s.2)).2)) (ps, n)
      = (ps ++ (xs.filter (fun x => decide (p x))).map (fun x => NL.Flt.mul (v x) (NL.Flt.ofInt (max (w x) 1))),
         ((xs.filter (fun x => decide (p x))).map (fun x => max (w x) 1)).foldl (· + ·) n) :=
  prod_loop p w (fun x k => NL.Flt.mul (v x) (NL.Flt.ofInt k)) xs ps n

theorem main : Prog.Statement := by
  intro F _ E pieces rows qs
  unfold New.summarize_quality Old.summarize_quality
  have h1 := count_loop (fun r : ScoreRow F => r.observation_count) rows 0
  have h2 := fun v : RoadQualitySegment F → F => prod_loop2 (fun s : RoadQualitySegment F => s.status = "observed") (fun s => s.observation_count) v qs [] 0
  dsimp only at h1 h2 ⊢
  rw [h1, h2]
  clear h1 h2
  simp only [List.nil_append, List.map_id', len_map, NL.sumInt]
  first
  | rfl
  | (trace_state
     refine bind_congr_right fun cov _ => ?_
     try congr 1
     all_goals try congr 1
     all_goals try congr 1
     all_goals try congr 1
     all_goals try congr 1
     all_goals try (funext s)
     all_goals try congr 1
     all_goals try (cases s.road_quality <;> rfl))
