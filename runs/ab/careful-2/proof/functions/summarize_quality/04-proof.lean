theorem sum_ones {α : Type} (xs : List α) : ∀ a : Int, (xs.map (fun _ => (1 : Int))).foldl (· + ·) a = a + len xs := by
  induction xs with
  | nil => intro a; simp
  | cons x xs ih => intro a; simp only [List.map_cons, List.foldl_cons, len_cons]; rw [ih]; omega

theorem max_eq (a : Int) : (if a < 1 then (1 : Int) else a) = max a 1 := by
  split <;> omega

theorem build {α β γ : Type} (p : α → Prop) [DecidablePred p] (w : α → β) (q : α → γ) (xs : List α) : ∀ (a : List β) (b : List γ),
    xs.foldl (fun (st : List β × List γ) x => if p x then (st.1 ++ [w x], st.2 ++ [q x]) else st) (a, b)
      = (a ++ (xs.filter (fun x => decide (p x))).map w, b ++ (xs.filter (fun x => decide (p x))).map q) := by
  induction xs with
  | nil => intro a b; simp
  | cons x xs ih =>
    intro a b
    by_cases h : p x
    · simp [h, ih]
    · simp [h, ih]

theorem main : Prog.Statement := by
  intro F _ E pieces rows qs
  unfold New.summarize_quality Old.summarize_quality
  have h1 : ∀ xs : List (ScoreRow F), sumInt (xs.map (fun _ => (1 : Int))) = len (xs.map (fun _ => (1 : Int))) := by
    intro xs; unfold sumInt; rw [sum_ones]; simp
  simp only [h1, List.map_id', max_eq]
  apply bind_congr_right
  intro cov _
  have hb := build (fun s : RoadQualitySegment F => s.status = "observed") (fun s => max s.observation_count (1 : Int))
    (fun s => (Flt.mul (match s.road_quality with | some g => (if ¬((Flt.eq g (Flt.lit 0 : F)) = true) then g else (Flt.lit 0 : F)) | none => (Flt.lit 0 : F)) (Flt.ofInt (max s.observation_count (1 : Int)) : F))) qs [] []
  simp only [List.nil_append] at hb
  have hs : ∀ (f g : (List Int × List F) → RoadQualitySegment F → (List Int × List F)) (s : List Int × List F), (∀ s x, f s x = g s x) → qs.foldl f s = qs.foldl g s :=
    fun f g s h => foldl_congr qs s fun s x _ => h s x
  rw [hs _ _ _ ?_, hb]
  · have key : ∀ (A B : Res F) (k : F → Res (QualitySummary F)), A = B → (A >>= k) = (B >>= k) := by
      intro A B k h; rw [h]
    simp only [len_map]
    apply key
    by_cases h0 : len (List.filter (fun x : RoadQualitySegment F => decide (x.status = "observed")) qs) = 0
    · simp only [h0, not_true_eq_false, ite_false]
    · simp only [h0, not_false_eq_true, ite_true]
      have pd : ∀ a a' b : F, a = a' → (pyDiv a b : Res F) = pyDiv a' b := by intro a a' b h; rw [h]
      apply pd
      apply congrArg Flt.sum
      apply List.map_congr_left
      intro x _
      cases x.road_quality <;> rfl
  · intro s x
    by_cases h : x.status = "observed"
    · simp only [h, ite_true]
      cases x.road_quality <;> rfl
    · simp only [h, ite_false]
