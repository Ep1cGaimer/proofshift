theorem get0 (a : Int) (t : List Int) : pyGet (a :: t) (0 : Int) = .ok a := by
  unfold pyGet pyPos
  rw [if_pos (by omega), if_pos (by simp only [List.length_cons]; omega)]
  rfl

theorem lne (a : Int) (t : List Int) : ¬ (len (a :: t) = (0 : Int)) := by
  simp only [len, List.length_cons]; omega

theorem getk {α : Type} (xs : List α) (k : Nat) (h : k < xs.length) : pyGet xs (k : Int) = .ok xs[k] := by
  have h1 : pyPos xs.length (k : Int) = some k := by
    unfold pyPos
    rw [if_pos (by omega), if_pos (by omega)]
    simp
  simp [pyGet, h1, h]

theorem mapM_snoc {α β : Type} (f : α → Res β) (xs : List α) (y : α) :
    List.mapM (m := Res) f (xs ++ [y]) = (List.mapM (m := Res) f xs >>= fun l => f y >>= fun z => .ok (l ++ [z])) := by
  induction xs with
  | nil =>
    rw [List.nil_append, mapM_cons', mapM_nil', mapM_nil']
    cases f y <;> rfl
  | cons x xs ih =>
    rw [List.cons_append, mapM_cons', mapM_cons', ih]
    cases f x with
    | error e => rfl
    | ok a =>
      cases List.mapM (m := Res) f xs with
      | error e => rfl
      | ok l => cases f y <;> rfl

theorem bind_eq_ok {α β : Type} {x : Res α} {f : α → Res β} {b : β} (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => exact absurd h (by simp)
  | ok a => exact ⟨a, rfl, h⟩

theorem strip_eq {F : Type} [NL.Flt F] (E : Ext F) (h : List Int) (K : Unit) (hne : h ≠ []) :
    (pyGet h (0 : Int) >>= fun u => if ¬(u = (0 : Int)) then (.ok h : Res (List Int)) else Shared.dup_strip E h (some K))
      = Shared.dup_strip E h (some K) := by
  cases h with
  | nil => exact absurd rfl hne
  | cons a t =>
    by_cases ha : a = 0
    · subst ha
      simp only [get0, not_true_eq_false, if_false, ok_bind]
    · unfold Shared.dup_strip
      simp only [lne, get0, ha, not_false_eq_true, not_true_eq_false, if_false, if_true, ok_bind, pure_eq_ok, decide_true]

theorem fold_ne {β γ : Type} {body : List Int × β → γ → Res (List Int × β)}
    (hb : ∀ s x s', body s x = .ok s' → s'.1.length = s.1.length + 1)
    (xs : List γ) (s t : List Int × β) (h : List.foldlM (m := Res) body s xs = .ok t) :
    t.1.length = s.1.length + xs.length := by
  induction xs generalizing s with
  | nil =>
    rw [foldlM_nil] at h
    cases h; simp
  | cons x xs ih =>
    rw [foldlM_cons] at h
    obtain ⟨a, h1, h2⟩ := bind_eq_ok h
    have := ih a h2
    have := hb s x a h1
    simp only [List.length_cons]; omega

theorem slice_neg (f : List Int) (m : Int) (hm : 0 < m) :
    pySlice f (none : Option Int) (some (-m)) = f.take (f.length - m.toNat) := by
  simp only [pySlice, pyBound, List.drop_zero]
  rw [if_neg (by omega)]
  congr 1; omega

theorem m1 (f : List Int) (n : Int) (k : Nat) (hk : k ≤ f.length) :
    ∃ L : List Int, List.mapM (m := Res) (fun i => pyGet f i >>= fun u => .ok ((n - i) * u))
        ((List.range k).map (fun k : Nat => (0 : Int) + (k : Int))) = .ok L ∧
      List.foldl (fun (st : List Int × Int) c => (st.1 ++ [st.2 * c], st.2 - (1 : Int))) ([], n) (f.take k) = (L, n - k) ∧
      L.length = k := by
  induction k with
  | zero => exact ⟨[], rfl, by simp, rfl⟩
  | succ k ih =>
    obtain ⟨L, h1, h2, h3⟩ := ih (by omega)
    have hlt : k < f.length := by omega
    refine ⟨L ++ [(n - k) * f[k]], ?_, ?_, by simp [h3]⟩
    · rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, mapM_snoc, h1, Int.zero_add]
      simp only [ok_bind, getk f k hlt]
    · have ht : f.take (k + 1) = f.take k ++ [f[k]] := by simp
      rw [ht, List.foldl_append, h2]
      simp only [List.foldl_cons, List.foldl_nil]
      congr 1; push_cast; omega

theorem main : Prog.Statement := by
  intro F _ E f m K
  unfold New.dup_diff New._dup_diff_ints Old.dup_diff Old.dup_degree_for0
  simp only [pure_eq_ok, bind_ok_right]
  by_cases hm : m ≤ 0
  · simp only [hm, if_true]
  · by_cases hn : len f - 1 < m
    · simp only [hm, hn, if_false, if_true]
    · simp only [hm, hn, if_false]
      have hl : len f = (f.length : Int) := rfl
      rw [slice_neg f m (by omega)]
      by_cases h1 : m = 1
      · simp only [h1, if_true]
        have hr : pyRange 0 (len f - 1) = (List.range (f.length - 1)).map (fun k : Nat => (0 : Int) + (k : Int)) := by
          unfold pyRange
          have : (len f - 1 - 0).toNat = f.length - 1 := by omega
          rw [this]
        obtain ⟨L, hL, hF, hlen⟩ := m1 f (len f - 1) (f.length - 1) (by omega)
        have ho : (1 : Int).toNat = 1 := rfl
        simp only [hr, hL, ho, hF, ok_bind]
        refine strip_eq E L K ?_
        intro h; rw [h] at hlen; simp only [List.length_nil] at hlen; omega
      · simp only [h1, if_false]
        refine bind_congr_right fun a ha => ?_
        refine strip_eq E a.1 K ?_
        obtain ⟨t, ht, hta⟩ := bind_eq_ok ha
        have hta' : a.1 = t.1 := by
          first
            | (cases hta; rfl)
            | (injection hta with hta; rw [← hta])
        rw [hta']
        have := fold_ne (by
          intro s x s' h
          simp only [pyRangeStep] at h
          rw [if_neg (by omega), if_neg (by omega)] at h
          simp only [ok_bind] at h
          injection h with h
          rw [← h]; simp) _ _ _ ht
        intro h; rw [h] at this
        simp only [List.length_nil, List.length_take] at this; omega
