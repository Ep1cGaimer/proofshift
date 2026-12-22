theorem get_nat (xs : List Int) (k : Nat) (h : k < xs.length) : pyGet xs (k : Int) = .ok (xs.getD k 0) := by
  simp [pyGet, pyPos, h]

theorem get_elem (xs : List Int) (k : Nat) (h : k < xs.length) : pyGet xs (k : Int) = .ok xs[k] := by
  simp [pyGet, pyPos, h]

theorem range_eq (n : Nat) : pyRange 0 (n : Int) = (List.range' 0 n).map (fun j : Nat => (j : Int)) := by
  rw [← List.range_eq_range']
  simp [pyRange]

theorem loop_same_aux {σ ρ α : Type} {f : σ → Int → Res (Step σ ρ)} {g : σ → α → Res (Step σ ρ)} (xs : List α)
    (step : ∀ k s, (h : k < xs.length) → g s xs[k] = f s (k : Int)) :
    ∀ n k s, k + n = xs.length →
      loopStep g s (xs.drop k) = loopStep f s ((List.range' k n).map (fun j : Nat => (j : Int))) := by
  intro n
  induction n with
  | zero =>
    intro k s hk
    have hk' : k = xs.length := by omega
    subst hk'
    simp [loopStep]
  | succ n ih =>
    intro k s hk
    have hlt : k < xs.length := by omega
    rw [List.drop_eq_getElem_cons hlt, List.range'_succ, List.map_cons]
    simp only [loopStep, step k s hlt]
    cases f s (k : Int) with
    | error e => rfl
    | ok r =>
      cases r with
      | next s' => exact ih (k + 1) s' (by omega)
      | stop s' => rfl
      | ret r => rfl

theorem loop_same {σ ρ α β : Type} {f : σ → Int → Res (Step σ ρ)} {g : σ → α → Res (Step σ ρ)} {K : σ ⊕ ρ → Res β}
    (xs : List α) (n : Int) (hn : n = (xs.length : Int)) {s : σ}
    (step : ∀ k s, (h : k < xs.length) → g s xs[k] = f s (k : Int)) :
    (loopStep g s xs >>= K) = (loopStep f s (pyRange 0 n) >>= K) := by
  subst hn
  rw [range_eq]
  have h := loop_same_aux xs step xs.length 0 s (by omega)
  rw [List.drop_zero] at h
  rw [h]

theorem enum_len (xs : List Int) : (pyEnum xs).length = xs.length := by simp [pyEnum]

theorem enum_get (xs : List Int) (k : Nat) (h : k < (pyEnum xs).length) (h' : k < xs.length) :
    (pyEnum xs)[k] = ((k : Int), xs[k]) := by simp [pyEnum]

theorem main : Prog.Statement := by
  intro F _ E a b
  unfold New.broadcast Old.broadcast
  simp only [pure_eq_ok, bind_ok_right, error_bind]
  by_cases hl : 0 ≤ len a - len b
  · have hmax : max (len a) (len b) = len a := by omega
    simp only [hmax, if_pos hl]
    refine loop_same (pyEnum a) _ (by rw [enum_len]; rfl) ?_
    intro k s h
    have hk : k < a.length := by rw [enum_len] at h; exact h
    have e1 : len a - 1 - (len a - 1 - (k : Int)) = (k : Int) := by omega
    have e2 : len b - 1 - (len a - 1 - (k : Int)) = (k : Int) - (len a - len b) := by omega
    have e3 : (0 ≤ (k : Int) - (len a - len b)) = (len a - len b ≤ (k : Int)) :=
      propext ⟨fun h => by omega, fun h => by omega⟩
    have e4 : (0 : Int) ≤ (k : Int) := by omega
    rw [enum_get a k h hk]
    simp only [e1, e2, e3, if_pos e4, get_elem a k hk, ok_bind]
  · have hmax : max (len a) (len b) = len b := by omega
    simp only [hmax, if_neg hl]
    refine loop_same (pyEnum b) _ (by rw [enum_len]; rfl) ?_
    intro k s h
    have hk : k < b.length := by rw [enum_len] at h; exact h
    have e1 : len b - 1 - (len b - 1 - (k : Int)) = (k : Int) := by omega
    have e2 : len a - 1 - (len b - 1 - (k : Int)) = (k : Int) + (len a - len b) := by omega
    have e4 : (0 : Int) ≤ (k : Int) := by omega
    rw [enum_get b k h hk]
    simp only [e1, e2, if_pos e4, get_elem b k hk, ok_bind]
