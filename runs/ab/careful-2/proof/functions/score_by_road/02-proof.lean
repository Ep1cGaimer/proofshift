theorem bind_grp {F β : Type} {body : (Dict String (List (Report F)) × Dict String (List (Report F))) → Report F → Res (Dict String (List (Report F)) × Dict String (List (Report F)))}
    {cont : (Dict String (List (Report F)) × Dict String (List (Report F))) → Res β} {rhs : Res β}
    (hb : ∀ g0 g x, body (g0, g) x = .ok (dictSet g x.road_segment_id ((dictGet? g x.road_segment_id).getD [] ++ [x]),
        dictSet g x.road_segment_id ((dictGet? g x.road_segment_id).getD [] ++ [x])))
    (xs : List (Report F)) : ∀ (g0 g : Dict String (List (Report F)))
    (_ : ∀ a d, (∀ k, (dictGet? d k).getD [] = (dictGet? g k).getD [] ++ xs.filter (fun r => decide (r.road_segment_id = k))) → cont (a, d) = rhs),
    (List.foldlM (m := Res) body (g0, g) xs >>= cont) = rhs := by
  induction xs with
  | nil => intro g0 g h; exact h g0 g (by simp)
  | cons x xs ih =>
    intro g0 g h
    rw [foldlM_cons, hb, ok_bind]
    apply ih
    intro a d hd
    apply h
    intro k
    rw [hd k, dictGet?_set]
    by_cases hk : x.road_segment_id = k
    · subst hk; simp
    · simp [hk]

abbrev Cell (F : Type) := Option F × Int × Option F

theorem loops {F β ρ : Type} {c : String → Res (Cell F)} {mk : Cell F → Int → ρ}
    {f : (Dict String (Cell F) × List ρ × Int) → String → Res (Dict String (Cell F) × List ρ × Int)}
    {g : (List ρ × Int) → String → Res (List ρ × Int)}
    {k1 : (Dict String (Cell F) × List ρ × Int) → Res β} {k2 : (List ρ × Int) → Res β}
    (hk : ∀ sc rows ord, k1 (sc, rows, ord) = k2 (rows, ord))
    (hg : ∀ rows ord k, g (rows, ord) k = (c k >>= fun v => .ok (rows ++ [mk v ord], ord + 1)))
    (hf1 : ∀ sc rows ord k v, dictGet? sc k = some v → f (sc, rows, ord) k = .ok (sc, rows ++ [mk v ord], ord + 1))
    (hf2 : ∀ sc rows ord k, dictGet? sc k = none → f (sc, rows, ord) k = (c k >>= fun v => .ok (dictSet sc k v, rows ++ [mk v ord], ord + 1)))
    (ids : List String) : ∀ (sc : Dict String (Cell F)) (rows : List ρ) (ord : Int)
    (_ : ∀ k v, dictGet? sc k = some v → c k = .ok v),
    (List.foldlM (m := Res) f (sc, rows, ord) ids >>= k1) = (List.foldlM (m := Res) g (rows, ord) ids >>= k2) := by
  induction ids with
  | nil => intro sc rows ord _; exact hk _ _ _
  | cons x xs ih =>
    intro sc rows ord inv
    rw [foldlM_cons, foldlM_cons, hg]
    cases h : dictGet? sc x with
    | some v =>
      rw [hf1 _ _ _ _ _ h, inv _ _ h]
      exact ih _ _ _ inv
    | none =>
      rw [hf2 _ _ _ _ h]
      cases hc : c x with
      | error e => rfl
      | ok v =>
        apply ih
        intro k w hw
        rw [dictGet?_set] at hw
        by_cases hkx : x = k
        · subst hkx; simp at hw; rw [hc, hw]
        · simp [hkx] at hw; exact inv _ _ hw

def tot {F : Type} [Flt F] (ms : List (Report F)) : F × F :=
  List.foldl (fun st report => (Flt.add st.1 (Flt.mul report.road_quality report.confidence), Flt.add st.2 report.confidence)) (Flt.lit 0, Flt.lit 0) ms

def c6 {F : Type} [Flt F] (ms : List (Report F)) : Res (Option F) :=
  if ¬((Flt.eq (tot ms).2 (Flt.lit 0 : F)) = true) then (pyDiv (tot ms).1 (tot ms).2 >>= fun u => pure (some u)) else pure none

def c8 {F : Type} [Flt F] (ms : List (Report F)) : Res (Option F) :=
  if (0 : Int) < len ms then (pyDiv (tot ms).2 (Flt.ofInt (len ms) : F) >>= fun u => pure (some u)) else pure none

def calc' {F : Type} [Flt F] (ms : List (Report F)) : Res (Cell F) :=
  c6 ms >>= fun a => c8 ms >>= fun b => .ok (a, len ms, b)

theorem main : Prog.Statement := by
  intro F _ E road_ids reports
  unfold New.score_by_road Old.score_by_road
  by_cases h0 : len road_ids = 0
  · have := len_eq_zero.1 h0
    subst this
    simp
  · simp only [h0, not_false_eq_true, not_true_eq_false, ite_false]
    apply bind_grp
    · intro g0 g x
      cases h : dictGet? g x.road_segment_id with
      | none => simp [dictHas, h]
      | some v => simp [dictHas, h, dictModify]
    · intro a d hd
      simp only [dictGet?_nil, Option.getD_none, List.nil_append] at hd
      apply loops (c := fun k => calc' (reports.filter (fun r => decide (r.road_segment_id = k))))
        (mk := fun v ord => ({ ordinal := ord, road_quality := v.1, observation_count := v.2.1, confidence := v.2.2 } : ScoreRow F))
      · intro sc rows ord; rfl
      · intro rows ord k
        simp only [List.map_id']
        generalize List.filter (fun r => decide (r.road_segment_id = k)) reports = ms
        show (c6 ms >>= fun a => c8 ms >>= fun b => .ok (rows ++ [_], ord + 1)) = _
        unfold calc'
        cases c6 ms with
        | error e => rfl
        | ok a => cases c8 ms <;> rfl
      · intro sc rows ord k v h
        simp [dictHas, h, dictGet]
      · intro sc rows ord k h
        simp only [hd]
        generalize List.filter (fun r => decide (r.road_segment_id = k)) reports = ms
        have hh : dictHas sc k = false := by simp [dictHas, h]
        simp only [hh, Bool.false_eq_true, not_false_eq_true, ite_true]
        show ((c6 ms >>= fun a => c8 ms >>= fun b => .ok (dictSet sc k (a, len ms, b))) >>= _) = _
        unfold calc'
        cases c6 ms with
        | error e => rfl
        | ok a =>
          cases c8 ms with
          | error e => rfl
          | ok b => simp [dictGet]
      · intro k v h; simp at h
