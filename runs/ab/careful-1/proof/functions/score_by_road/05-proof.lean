variable {F : Type} [Flt F]

abbrev Score (F : Type) := Option F × Int × Option F

def sums (ms : List (Report F)) : F × F :=
  ms.foldl (fun st r => (Flt.add st.1 (Flt.mul r.road_quality r.confidence), Flt.add st.2 r.confidence)) (Flt.lit 0, Flt.lit 0)

def ratio (a b : F) : Res (Option F) :=
  (if ¬((Flt.eq b (Flt.lit 0 : F)) = true) then (do
      let u ← pyDiv a b
      pure (some u)) else pure (none : (Option F)) : Res (Option F))

def avg (b : F) (n : Int) : Res (Option F) :=
  (if (0 : Int) < n then (do
      let u ← pyDiv b (Flt.ofInt n : F)
      pure (some u)) else pure (none : (Option F)) : Res (Option F))

def calc' (ms : List (Report F)) : Res (Score F) :=
  ratio (sums ms).1 (sums ms).2 >>= fun a => avg (sums ms).2 (len ms) >>= fun b => .ok (a, len ms, b)

def mkRow (o : Int) (v : Score F) : ScoreRow F :=
  { ordinal := o, road_quality := v.1, observation_count := v.2.1, confidence := v.2.2 }

def pick (reports : List (Report F)) (k : String) := reports.filter (fun r => decide (r.road_segment_id = k))

def oldStep (reports : List (Report F)) (st : List (ScoreRow F) × Int) (k : String) : Res (List (ScoreRow F) × Int) :=
  ratio (sums ((pick reports k).map (fun r => r))).1 (sums ((pick reports k).map (fun r => r))).2 >>= fun a =>
  avg (sums ((pick reports k).map (fun r => r))).2 (len ((pick reports k).map (fun r => r))) >>= fun b =>
  .ok (st.1 ++ [mkRow st.2 (a, len ((pick reports k).map (fun r => r)), b)], st.2 + 1)

def groupStep (st : Dict String (List (Report F)) × Dict String (List (Report F))) (r : Report F) :
    Res (Dict String (List (Report F)) × Dict String (List (Report F))) := do
  let d ← (if (dictHas st.2 r.road_segment_id) = true then do
      let u ← dictModify st.2 r.road_segment_id (fun c => pure (c ++ [r]))
      let b := u
      pure b
    else do
      pure (dictSet st.2 r.road_segment_id [r]))
  pure (d, d)

def newStep (g : Dict String (List (Report F))) (st : Dict String (Score F) × List (ScoreRow F) × Int) (k : String) :
    Res (Dict String (Score F) × List (ScoreRow F) × Int) := do
  let sc ← (if ¬((dictHas st.1 k) = true) then do
      let a ← ratio (sums ((dictGet? g k).getD [])).1 (sums ((dictGet? g k).getD [])).2
      let b ← avg (sums ((dictGet? g k).getD [])).2 (len ((dictGet? g k).getD []))
      pure (dictSet st.1 k (a, len ((dictGet? g k).getD []), b))
    else do
      pure st.1)
  let v ← dictGet sc k
  pure (sc, st.2.1 ++ [mkRow st.2.2 v], st.2.2 + 1)

theorem old_eq (reports : List (Report F)) (st : List (ScoreRow F) × Int) (k : String) :
    oldStep reports st k = (calc' (pick reports k) >>= fun v => .ok (st.1 ++ [mkRow st.2 v], st.2 + 1)) := by
  simp [oldStep, calc']

theorem new_none (g : Dict String (List (Report F))) (st : Dict String (Score F) × List (ScoreRow F) × Int) (k : String)
    (h : dictGet? st.1 k = none) :
    newStep g st k = (calc' ((dictGet? g k).getD []) >>= fun v => .ok (dictSet st.1 k v, st.2.1 ++ [mkRow st.2.2 v], st.2.2 + 1)) := by
  simp [newStep, calc', dictHas, h, dictGet]

theorem new_some (g : Dict String (List (Report F))) (st : Dict String (Score F) × List (ScoreRow F) × Int) (k : String)
    (v : Score F) (h : dictGet? st.1 k = some v) :
    newStep g st k = .ok (st.1, st.2.1 ++ [mkRow st.2.2 v], st.2.2 + 1) := by
  simp [newStep, dictHas, h, dictGet]

theorem group_ok (rs : List (Report F)) : ∀ st, ∃ out, List.foldlM (m := Res) groupStep st rs = .ok out ∧
    ∀ k, (dictGet? out.2 k).getD [] = (dictGet? st.2 k).getD [] ++ pick rs k := by
  induction rs with
  | nil => intro st; exact ⟨st, rfl, by simp [pick]⟩
  | cons r rs ih =>
    intro st
    have hs : ∃ d, groupStep st r = .ok (d, d) ∧ ∀ k, (dictGet? d k).getD [] = (dictGet? st.2 k).getD [] ++ pick [r] k := by
      cases h : dictGet? st.2 r.road_segment_id with
      | none =>
        refine ⟨dictSet st.2 r.road_segment_id [r], by simp [groupStep, dictHas, h], fun k => ?_⟩
        by_cases hk : r.road_segment_id = k
        · subst hk; simp [h, pick]
        · simp [hk, pick]
      | some v =>
        refine ⟨dictSet st.2 r.road_segment_id (v ++ [r]), by simp [groupStep, dictHas, h, dictModify], fun k => ?_⟩
        by_cases hk : r.road_segment_id = k
        · subst hk; simp [h, pick]
        · simp [hk, pick]
    obtain ⟨d, hd, hd'⟩ := hs
    obtain ⟨out, ho, ho'⟩ := ih (d, d)
    refine ⟨out, by rw [foldlM_cons, hd]; exact ho, fun k => ?_⟩
    rw [ho', hd', List.append_assoc]
    congr 1
    simp only [pick, ← List.filter_append, List.singleton_append]

theorem bc {α β : Type} {x y : Res α} {f g : α → Res β} (h : x = y) (h2 : f = g) : (x >>= f) = (y >>= g) := by
  rw [h, h2]

theorem main : Prog.Statement := by
  intro F _ E ids reports
  have hn : New.score_by_road E ids reports =
      (List.foldlM (m := Res) groupStep ([], []) reports >>= fun g =>
        List.foldlM (m := Res) (newStep g.2) ([], [], 0) ids >>= fun st => .ok st.2.1) := by
    unfold New.score_by_road
    refine bc ?_ ?_
    · refine congrArg (fun f => List.foldlM (m := Res) f _ _) ?_
      funext st r
      first | rfl | (trace_state; unfold groupStep; rfl)
    · funext g
      refine bc ?_ ?_
      · refine congrArg (fun f => List.foldlM (m := Res) f _ _) ?_
        funext st r
        first | rfl | (trace_state; unfold newStep; dsimp only; trace_state; congr 1)
      · funext st
        rfl
  have ho : Old.score_by_road E ids reports =
      (List.foldlM (m := Res) (oldStep reports) ([], 0) ids >>= fun st => .ok st.1) := rfl
  obtain ⟨g, hg, hg'⟩ := group_ok reports ([], [])
  have hg2 : ∀ k, (dictGet? g.2 k).getD [] = pick reports k := by intro k; simpa using hg' k
  rw [hn, ho, hg, ok_bind]
  rcases foldlM_rel (f := newStep g.2) (g := oldStep reports)
      (fun s t => s.2 = t ∧ ∀ k v, dictGet? s.1 k = some v → calc' (pick reports k) = .ok v) ids ([], [], 0) ([], 0)
      ⟨rfl, by simp⟩
      (by
        intro s t k _ hR
        obtain ⟨rfl, hc⟩ := hR
        rw [old_eq]
        cases h : dictGet? s.1 k with
        | some v =>
          rw [new_some _ _ _ v h, hc k v h]
          exact .inl ⟨_, _, rfl, rfl, rfl, hc⟩
        | none =>
          rw [new_none _ _ _ h, hg2]
          cases hv : calc' (pick reports k) with
          | error e => exact .inr ⟨e, rfl, rfl⟩
          | ok v =>
            refine .inl ⟨_, _, rfl, rfl, rfl, ?_⟩
            intro k' v' h'
            by_cases hk : k = k'
            · subst hk; simp at h'; subst h'; exact hv
            · simp [hk] at h'; exact hc k' v' h') with ⟨s', t', hs, ht, h, _⟩ | ⟨e, hs, ht⟩
  · rw [hs, ht, ← h]; rfl
  · rw [hs, ht]; rfl
