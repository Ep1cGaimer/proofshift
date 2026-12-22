theorem pyGet_nat {α : Type} (xs : List α) (k : Nat) :
    pyGet xs (k : Int) = match xs[k]? with | some x => .ok x | none => .error .index := by
  by_cases h : k < xs.length
  · simp [pyGet, pyPos, h]
  · have h' : xs[k]? = none := by simp; omega
    simp [pyGet, pyPos, h]

theorem enum_range {α : Type} (xs : List α) : pyRange 0 (len xs) = (pyEnum xs).map Prod.fst := by
  apply List.ext_getElem
  · simp [pyRange, pyEnum, len]
  · intro i h1 h2
    simp [pyRange, pyEnum]

theorem enum_mem {α : Type} {xs : List α} {p : Int × α} (h : p ∈ pyEnum xs) :
    pyGet xs p.1 = .ok p.2 ∧ 0 ≤ p.1 ∧ p.1 < len xs := by
  simp only [pyEnum, List.mem_map] at h
  obtain ⟨⟨x, k⟩, hk, rfl⟩ := h
  have hk' : xs[k]? = some x := List.mem_zipIdx_iff_getElem?.mp hk
  have hlt : k < xs.length := (List.getElem?_eq_some_iff.mp hk').1
  refine ⟨?_, by simp, by simp [len]; omega⟩
  show pyGet xs (k : Int) = .ok x
  rw [pyGet_nat, hk']

theorem foldlM_range_enum {α σ : Type} (xs : List α) (f : σ → Int → Res σ) (g : σ → Int × α → Res σ) (s : σ)
    (h : ∀ s i x, pyGet xs i = .ok x → 0 ≤ i → i < len xs → f s i = g s (i, x)) :
    List.foldlM (m := Res) f s (pyRange 0 (len xs)) = List.foldlM (m := Res) g s (pyEnum xs) := by
  rw [enum_range, List.foldlM_map]
  apply foldlM_congr
  rintro s ⟨i, x⟩ hx
  obtain ⟨h1, h2, h3⟩ := enum_mem hx
  exact h s i x h1 h2 h3

theorem loopStep_map {α β σ ρ : Type} (ys : List β) (k : β → α) (f : σ → α → Res (Step σ ρ)) (g : σ → β → Res (Step σ ρ)) (s : σ)
    (h : ∀ s, ∀ y ∈ ys, f s (k y) = g s y) : loopStep f s (ys.map k) = loopStep g s ys := by
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, loopStep, h s y (by simp)]
    split
    · exact ih _ fun s z hz => h s z (by simp [hz])
    · rfl
    · rfl
    · rfl

theorem bind_left {α β : Type} {x y : Res α} (f : α → Res β) (h : x = y) : (x >>= f) = (y >>= f) := by rw [h]

theorem main : Prog.Statement := by
  intro F _ E self sizes
  unfold New.expand Old.expand
  dsimp only
  by_cases h : len sizes < len self
  · have h' : len sizes - len self < 0 := by omega
    rw [if_pos h, if_pos h']
  · have h' : ¬ len sizes - len self < 0 := by omega
    rw [if_neg h, if_neg h']
    by_cases h0 : len sizes = 0
    · have : sizes = [] := len_eq_zero.mp h0
      subst this
      rw [if_pos h0]; rfl
    · rw [if_neg h0, enum_range]
      refine bind_left _ (Eq.symm (loopStep_map _ _ _ _ _ ?_))
      rintro s ⟨i, x⟩ hx
      obtain ⟨hx1, _, _⟩ := enum_mem hx
      have e : (len self - 1) - ((len sizes - 1) - i) = i - (len sizes - len self) := by omega
      simp only [e] at hx1 ⊢
      generalize len sizes - len self = lead
      simp only [hx1, ok_bind]
      by_cases hl : lead ≤ i
      · have h1 : 0 ≤ i - lead := by omega
        have h2 : ¬ i - lead < 0 := by omega
        have h3 : ¬ i < lead := by omega
        simp only [hl, h1, h2, h3, if_true, if_false]
        cases pyGet self (i - lead) with
        | error e => rfl
        | ok v =>
          by_cases h4 : x = -1
          · simp only [h4, if_true, ok_bind, pure_eq_ok, not_true_eq_false, if_false]
          · simp only [h4, if_false, ok_bind, pure_eq_ok]
      · have h1 : ¬ 0 ≤ i - lead := by omega
        have h2 : i - lead < 0 := by omega
        have h3 : i < lead := by omega
        simp only [hl, h1, h2, h3, if_true, if_false, ok_bind, pure_eq_ok]
