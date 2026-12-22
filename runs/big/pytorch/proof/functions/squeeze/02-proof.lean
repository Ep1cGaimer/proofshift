theorem wrap_ok {F : Type} [NL.Flt F] (E : Ext F) (dim n : Int)
    (h : ¬ ((if dim < (0 : Int) then dim + n else dim) < (0 : Int) ∨ n ≤ (if dim < (0 : Int) then dim + n else dim))) :
    Shared.maybe_wrap_dim E dim n true = .ok (if dim < (0 : Int) then dim + n else dim) := by
  unfold Shared.maybe_wrap_dim
  by_cases hd : dim < 0
  · simp only [hd, if_true] at h ⊢
    have h1 : ¬ n ≤ 0 := by omega
    have h2 : ¬ (dim < -n ∨ n - 1 < dim) := by omega
    simp only [h1, h2, if_false, pure_eq_ok]
  · simp only [hd, if_false] at h ⊢
    have h1 : ¬ n ≤ 0 := by omega
    have h2 : ¬ (dim < -n ∨ n - 1 < dim) := by omega
    simp only [h1, h2, if_false, pure_eq_ok]

theorem wrap_step {F : Type} [NL.Flt F] (E : Ext F) (dim n : Int) :
    (if (if dim < (0 : Int) then dim + n else dim) < (0 : Int) ∨ n ≤ (if dim < (0 : Int) then dim + n else dim) then
        (Shared.maybe_wrap_dim E dim n true >>= fun u => pure u)
      else pure (if dim < (0 : Int) then dim + n else dim) : NL.Res Int) = Shared.maybe_wrap_dim E dim n true := by
  by_cases h : ((if dim < (0 : Int) then dim + n else dim) < (0 : Int) ∨ n ≤ (if dim < (0 : Int) then dim + n else dim))
  · rw [if_pos h]; simp
  · rw [if_neg h, wrap_ok E dim n h]; rfl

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

theorem main : Prog.Statement := by
  intro F _ E li dim
  unfold New.squeeze Old.squeeze
  dsimp only
  rw [wrap_step]
  apply bind_congr_right
  intro d _
  simp only [pure_eq_ok, bind_ok_right]
  refine Eq.trans ?_ (foldlM_range_enum li _ (fun out p => .ok (if ¬ p.1 = d ∨ ¬ p.2 = 1 then out ++ [p.2] else out)) [] ?_).symm
  · rw [foldlM_ok]
  · intro s i x hx _ _
    by_cases h1 : i = d <;> by_cases h2 : x = 1 <;> simp_all
