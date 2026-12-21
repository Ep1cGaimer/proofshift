variable {F : Type} [Flt F]

def cstep (n : Int) (row : ScoreRow F) : Int :=
  if (¬(row.observation_count = (0 : Int))) ∧ ((0 : Int) < row.observation_count) then n + 1 else n

def gval (segment : RoadQualitySegment F) (w : Int) : F :=
  Flt.mul (match segment.road_quality with | some got => (if ¬((Flt.eq got (Flt.lit 0 : F)) = true) then got else (Flt.lit 0 : F)) | none => (Flt.lit 0 : F)) (Flt.ofInt w : F)

def wt (s : RoadQualitySegment F) : Int := if s.observation_count < (1 : Int) then (1 : Int) else s.observation_count

def wstep (st : List F × Int) (s : RoadQualitySegment F) : List F × Int :=
  let r := if s.status = "observed" then (st.1 ++ [gval s (wt s)], st.2 + wt s) else (st.1, st.2)
  (r.1, r.2)

def obs (segs : List (RoadQualitySegment F)) := segs.filter (fun s => decide (s.status = "observed"))

def finish (c : F) (ws : List F) (n : Int) (t : Int) : Res (QualitySummary F) := do
  let q ← (if ¬(n = (0 : Int)) then (do
    let u ← pyDiv (Flt.sum ws) (Flt.ofInt t : F)
    pure u) else pure (Flt.lit 4632233691727265792 : F) : Res F)
  pure ({ quality := q, coverage := c } : QualitySummary F)

theorem wt_eq (s : RoadQualitySegment F) : wt s = max s.observation_count 1 := by
  unfold wt; split <;> omega

theorem count_eq (rows : List (ScoreRow F)) : ∀ n : Int,
    rows.foldl cstep n = (List.map (fun _ => (1 : Int)) (List.filter (fun row => (decide ((0 : Int) < (if ¬(row.observation_count = (0 : Int)) then row.observation_count else (0 : Int))))) rows)).foldl (· + ·) n := by
  induction rows with
  | nil => intro n; rfl
  | cons r rows ih =>
    intro n
    rw [List.foldl_cons, ih]
    by_cases h : 0 < r.observation_count
    · have h0 : ¬ r.observation_count = 0 := by omega
      simp [cstep, h, h0]
    · by_cases h0 : r.observation_count = 0 <;> simp [cstep, h, h0]

theorem w_eq (segs : List (RoadQualitySegment F)) : ∀ (w : List F) (t : Int),
    segs.foldl wstep (w, t) = (w ++ (obs segs).map (fun s => gval s (max s.observation_count 1)),
      ((obs segs).map (fun s => max s.observation_count 1)).foldl (· + ·) t) := by
  induction segs with
  | nil => intro w t; simp [obs]
  | cons s segs ih =>
    intro w t
    rw [List.foldl_cons]
    by_cases h : s.status = "observed"
    · have e : wstep (w, t) s = (w ++ [gval s (max s.observation_count 1)], t + max s.observation_count 1) := by
        simp [wstep, h, wt_eq]
      rw [e, ih]; simp [obs, h]
    · have e : wstep (w, t) s = (w, t) := by simp [wstep, h]
      rw [e, ih]; simp [obs, h]

theorem main : Prog.Statement := by
  intro F _ E pieces rows segs
  have hn : New.summarize_quality E pieces rows segs =
      (pyIntDiv (rows.foldl cstep 0) (len pieces) >>= fun c =>
        finish c (segs.foldl wstep ([], 0)).1 (len (segs.foldl wstep ([], 0)).1) (segs.foldl wstep ([], 0)).2) := rfl
  have ho : Old.summarize_quality E pieces rows segs =
      (pyIntDiv (sumInt (List.map (fun _ => (1 : Int)) (List.filter (fun row => (decide ((0 : Int) < (if ¬(row.observation_count = (0 : Int)) then row.observation_count else (0 : Int))))) rows))) (len pieces) >>= fun c =>
        finish c (((obs segs).map (fun s => s)).map (fun s => gval s (max s.observation_count 1))) (len ((obs segs).map (fun s => s)))
          (sumInt (((obs segs).map (fun s => s)).map (fun s => max s.observation_count 1)))) := rfl
  rw [hn, ho, count_eq, w_eq]
  simp [sumInt]
