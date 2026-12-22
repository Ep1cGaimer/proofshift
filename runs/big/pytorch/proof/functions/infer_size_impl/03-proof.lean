theorem get_nat (xs : List Int) (k : Nat) (h : k < xs.length) : pyGet xs (k : Int) = .ok (xs.getD k 0) := by
  simp [pyGet, pyPos, h]

theorem get_elem (xs : List Int) (k : Nat) (h : k < xs.length) : pyGet xs (k : Int) = .ok xs[k] := by
  simp [pyGet, pyPos, h]

theorem copy_eq {F : Type} [Flt F] (E : Ext F) (xs : List Int) : Old._copy E xs = xs := by
  have h := foldl_append_map (fun x : Int => x) xs []
  simpa [Old._copy] using h

theorem map_same (xs : List Int) : xs.map (fun x => x) = xs := by simp

theorem range_eq (n : Nat) : pyRange 0 (n : Int) = (List.range' 0 n).map (fun j : Nat => (j : Int)) := by
  rw [← List.range_eq_range']
  simp [pyRange]

theorem loop_rel {σ τ ρ α : Type} {f : σ → Int → Res (Step σ ρ)} {g : τ → α → Res (Step τ ρ)}
    (R : Nat → σ → τ → Prop) (xs : List α)
    (step : ∀ k s t, (h : k < xs.length) → R k s t →
      (∃ s' t', f s (k : Int) = .ok (.next s') ∧ g t xs[k] = .ok (.next t') ∧ R (k + 1) s' t') ∨
      (∃ e, f s (k : Int) = .error e ∧ g t xs[k] = .error e)) :
    ∀ n k s t, k + n = xs.length → R k s t →
      (∃ s' t', loopStep f s ((List.range' k n).map (fun j : Nat => (j : Int))) = .ok (.inl s') ∧
        loopStep g t (xs.drop k) = .ok (.inl t') ∧ R xs.length s' t') ∨
      (∃ e, loopStep f s ((List.range' k n).map (fun j : Nat => (j : Int))) = .error e ∧
        loopStep g t (xs.drop k) = .error e) := by
  intro n
  induction n with
  | zero =>
    intro k s t hk hr
    have hk' : k = xs.length := by omega
    subst hk'
    exact .inl ⟨s, t, rfl, by simp [loopStep], hr⟩
  | succ n ih =>
    intro k s t hk hr
    have hlt : k < xs.length := by omega
    rw [List.drop_eq_getElem_cons hlt, List.range'_succ, List.map_cons]
    rcases step k s t hlt hr with ⟨s', t', h1, h2, h3⟩ | ⟨e, h1, h2⟩
    · simp only [loopStep, h1, h2]
      exact ih (k + 1) s' t' (by omega) h3
    · exact .inr ⟨e, by simp only [loopStep, h1], by simp only [loopStep, h2]⟩

theorem loop_bind {σ τ ρ α β : Type} {f : σ → Int → Res (Step σ ρ)} {g : τ → α → Res (Step τ ρ)}
    {K1 : σ ⊕ ρ → Res β} {K2 : τ ⊕ ρ → Res β} (R : Nat → σ → τ → Prop) (xs : List α) (n : Int) (hn : n = (xs.length : Int))
    {s : σ} {t : τ} (h0 : R 0 s t)
    (step : ∀ k s t, (h : k < xs.length) → R k s t →
      (∃ s' t', f s (k : Int) = .ok (.next s') ∧ g t xs[k] = .ok (.next t') ∧ R (k + 1) s' t') ∨
      (∃ e, f s (k : Int) = .error e ∧ g t xs[k] = .error e))
    (fin : ∀ s t, R xs.length s t → K2 (.inl t) = K1 (.inl s)) :
    (loopStep g t xs >>= K2) = (loopStep f s (pyRange 0 n) >>= K1) := by
  subst hn
  rw [range_eq]
  have h := loop_rel R xs step xs.length 0 s t (by omega) h0
  rw [List.drop_zero] at h
  rcases h with ⟨s', t', h1, h2, h3⟩ | ⟨e, h1, h2⟩
  · rw [h1, h2]
    exact fin s' t' h3
  · rw [h1, h2]
    rfl

theorem main : Prog.Statement := by
  intro F _ E shape numel
  unfold New.infer_size_impl Old.infer_size_impl
  simp only [pure_eq_ok, bind_ok_right, error_bind, copy_eq, map_same]
  refine loop_bind (fun k (s : Option Int × Int) (t : Int × Int × Int) => t.2.2 = (k : Int) ∧ s.2 = t.1 ∧
    ((s.1 = none ∧ t.2.1 = -1) ∨ ∃ j : Nat, s.1 = some (j : Int) ∧ t.2.1 = (j : Int))) shape _ rfl ?_ ?_ ?_
  · exact ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  · intro k s t h hr
    obtain ⟨o, m⟩ := s
    obtain ⟨m', i, d⟩ := t
    obtain ⟨hd, hm, hi⟩ := hr
    simp only at hd hm hi
    subst hd
    subst hm
    have hg := get_elem shape k h
    generalize shape[k] = v at hg ⊢
    by_cases h1 : v = -1
    · subst h1
      rcases hi with ⟨rfl, rfl⟩ | ⟨j, rfl, rfl⟩
      · exact .inl ⟨(some (k : Int), m), (m, (k : Int), (k : Int) + 1), by simp [hg], by simp, by simp, rfl, .inr ⟨k, rfl, rfl⟩⟩
      · exact .inr ⟨.other "AssertionError", by simp [hg], by simp⟩
    · by_cases h2 : 0 ≤ v
      · exact .inl ⟨(o, m * v), (m * v, i, (k : Int) + 1), by simp [hg, h1, h2], by simp [h2], by simp, rfl, hi⟩
      · exact .inr ⟨.other "AssertionError", by simp [hg, h1, h2], by simp [h1, h2]⟩
  · intro s t hr
    obtain ⟨o, m⟩ := s
    obtain ⟨m', i, d⟩ := t
    obtain ⟨hd, hm, hi⟩ := hr
    simp only at hd hm hi
    subst hd
    subst hm
    rcases hi with ⟨rfl, rfl⟩ | ⟨j, rfl, rfl⟩
    · by_cases hn : numel = m
      · simp [hn]
      · simp [hn]
    · by_cases hn : numel = m
      · simp [hn]
      · by_cases hp : 0 < m
        · have hp' : ¬ m ≤ 0 := by omega
          have hj : ¬ ((j : Int) < 0) := by omega
          cases hq : pyMod numel m with
          | error e => simp [hn, hp, hp', hj, hq]
          | ok r =>
            by_cases hz : r = 0
            · simp [hn, hp, hp', hj, hq, hz]
            · simp [hn, hp, hp', hj, hq, hz]
        · have hp' : m ≤ 0 := by omega
          simp [hn, hp, hp']
