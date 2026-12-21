theorem fold_fin {α σ τ ρ : Type} {f : σ → α → NL.Res σ} {g : τ → α → NL.Res τ} (R : σ → τ → Prop) (xs : List α) (s : σ) (t : τ)
    (p : σ → NL.Res ρ) (q : τ → NL.Res ρ) (h0 : R s t)
    (step : ∀ s t, ∀ x ∈ xs, R s t →
      (∃ s' t', f s x = .ok s' ∧ g t x = .ok t' ∧ R s' t') ∨ (∃ e, f s x = .error e ∧ g t x = .error e))
    (hout : ∀ s t, R s t → p s = q t) :
    (List.foldlM (m := NL.Res) f s xs >>= p) = (List.foldlM (m := NL.Res) g t xs >>= q) := by
  rcases foldlM_rel R xs s t h0 step with ⟨s', t', hs, ht, h⟩ | ⟨e, hs, ht⟩
  · rw [hs, ht]; exact hout _ _ h
  · rw [hs, ht]; rfl

section
variable {F : Type} [NL.Flt F]

def tot (ms : List (Report F)) : F × F :=
  ms.foldl (fun s r => (NL.Flt.add s.1 (NL.Flt.mul r.road_quality r.confidence), NL.Flt.add s.2 r.confidence))
    ((NL.Flt.lit 0 : F), (NL.Flt.lit 0 : F))

def qOf (ms : List (Report F)) : NL.Res (Option F) :=
  if ¬((NL.Flt.eq (tot ms).2 (NL.Flt.lit 0 : F)) = true) then (NL.pyDiv (tot ms).1 (tot ms).2 >>= fun u => pure (some u)) else pure none

def cOf (ms : List (Report F)) : NL.Res (Option F) :=
  if (0 : Int) < NL.len ms then (NL.pyDiv (tot ms).2 (NL.Flt.ofInt (NL.len ms) : F) >>= fun u => pure (some u)) else pure none

def calcM (ms : List (Report F)) : NL.Res (Option F × Int × Option F) :=
  qOf ms >>= fun a => cOf ms >>= fun b => .ok (a, NL.len ms, b)

def M (reports : List (Report F)) (k : String) : List (Report F) :=
  List.map (fun report => report) (List.filter (fun report => (decide (report.road_segment_id = k))) reports)

def G (g : NL.Dict String (List (Report F))) (k : String) : List (Report F) := (NL.dictGet? g k).getD []

def oldS (reports : List (Report F)) (s : List (ScoreRow F) × Int) (k : String) : NL.Res (List (ScoreRow F) × Int) :=
  qOf (M reports k) >>= fun a => cOf (M reports k) >>= fun b =>
    pure (s.1 ++ [({ ordinal := s.2, road_quality := a, observation_count := NL.len (M reports k), confidence := b } : ScoreRow F)], s.2 + 1)

def newS (g : NL.Dict String (List (Report F))) (s : NL.Dict String (Option F × Int × Option F) × List (ScoreRow F) × Int) (k : String) :
    NL.Res (NL.Dict String (Option F × Int × Option F) × List (ScoreRow F) × Int) :=
  (if ¬((NL.dictHas s.1 k) = true) then
      (qOf (G g k) >>= fun a => cOf (G g k) >>= fun b => pure (NL.dictSet s.1 k (a, NL.len (G g k), b)))
    else pure s.1) >>= fun sc => NL.dictGet sc k >>= fun v =>
    pure (sc, s.2.1 ++ [({ ordinal := s.2.2, road_quality := v.1, observation_count := v.2.1, confidence := v.2.2 } : ScoreRow F)], s.2.2 + 1)

end

theorem main : Prog.Statement := by
  intro F _ E ids reports
  have hO : Old.score_by_road E ids reports
      = (List.foldlM (m := NL.Res) (oldS reports) ([], 0) ids >>= fun s => pure s.1) := rfl
  have hN : New.score_by_road E ids reports
      = (List.foldlM (m := NL.Res) (fun (d : NL.Dict String (List (Report F))) (x : Report F) =>
            NL.dictModify (NL.dictSetDefault d x.road_segment_id []) x.road_segment_id (fun old => pure (old ++ [x])) >>= fun u => pure u) [] reports
          >>= fun g => List.foldlM (m := NL.Res) (newS g) ([], [], 0) ids >>= fun s => pure s.2.1) := rfl
  rw [hO, hN]
  clear hO hN
  obtain ⟨g, run, same⟩ := group_by (fun r : Report F => r.road_segment_id) (fun r => r) reports []
  simp only [pure_eq_ok, bind_ok_right]
  dsimp only at run
  rw [run, ok_bind]
  have hm : ∀ k, G g k = M reports k := by
    intro k
    have h := same k
    simp only [dictGet?_nil, Option.getD_none, List.nil_append] at h
    exact h
  refine fold_fin (fun s t => s.2.1 = t.1 ∧ s.2.2 = t.2 ∧ ∀ k v, NL.dictGet? s.1 k = some v → calcM (M reports k) = .ok v)
    ids _ _ _ _ ⟨rfl, rfl, by intro k v h; simp at h⟩ ?_ ?_
  · rintro ⟨sc, rows, o⟩ ⟨rows', o'⟩ k _ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    subst h1 h2
    cases h : NL.dictGet? sc k with
    | some v =>
      have hc := h3 k v h
      refine .inl ⟨(sc, rows ++ [⟨o, v.1, v.2.1, v.2.2⟩], o + 1), (rows ++ [⟨o, v.1, v.2.1, v.2.2⟩], o + 1), ?_, ?_, rfl, rfl, h3⟩
      · simp [newS, NL.dictHas, NL.dictGet, h]
      · unfold calcM at hc
        unfold oldS
        cases hq : qOf (M reports k) with
        | error e => rw [hq] at hc; cases hc
        | ok a =>
          cases hb : cOf (M reports k) with
          | error e => rw [hq, hb] at hc; cases hc
          | ok b =>
            rw [hq, hb] at hc
            simp only [ok_bind] at hc
            injection hc with hc
            subst hc
            rfl
    | none =>
      cases hq : qOf (M reports k) with
      | error e => exact .inr ⟨e, by simp [newS, NL.dictHas, h, hm, hq], by simp [oldS, hq]⟩
      | ok a =>
        cases hb : cOf (M reports k) with
        | error e => exact .inr ⟨e, by simp [newS, NL.dictHas, h, hm, hq, hb], by simp [oldS, hq, hb]⟩
        | ok b =>
          refine .inl ⟨(NL.dictSet sc k (a, NL.len (M reports k), b), rows ++ [⟨o, a, NL.len (M reports k), b⟩], o + 1),
            (rows ++ [⟨o, a, NL.len (M reports k), b⟩], o + 1),
            by simp [newS, NL.dictHas, NL.dictGet, h, hm, hq, hb], by simp [oldS, hq, hb], rfl, rfl, fun k' v' hv => ?_⟩
          dsimp only at hv
          rw [dictGet?_set] at hv
          by_cases hk : k = k'
          · subst hk
            rw [if_pos rfl] at hv
            injection hv with hv
            subst hv
            simp [calcM, hq, hb]
          · rw [if_neg hk] at hv
            exact h3 k' v' hv
  · rintro s t ⟨h1, _⟩
    rw [h1]
