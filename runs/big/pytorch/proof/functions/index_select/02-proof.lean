theorem wrap_step2 {F : Type} [NL.Flt F] (E : Ext F) (dim n : Int) :
    (if dim < (0 : Int) ∨ n ≤ dim then (Shared.maybe_wrap_dim E dim n true >>= fun u => pure u)
      else pure dim : NL.Res Int) = Shared.maybe_wrap_dim E dim n true := by
  by_cases h : (dim < (0 : Int) ∨ n ≤ dim)
  · rw [if_pos h]; simp
  · rw [if_neg h]
    have h1 : ¬ n ≤ 0 := by omega
    have h2 : ¬ (dim < -n ∨ n - 1 < dim) := by omega
    have h3 : ¬ dim < 0 := by omega
    unfold Shared.maybe_wrap_dim
    simp only [h1, h2, h3, if_false, pure_eq_ok]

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

theorem wrap_range {F : Type} [NL.Flt F] (E : Ext F) (dim n d : Int) (hn : 0 ≤ n)
    (h : Shared.maybe_wrap_dim E dim n true = .ok d) : 0 ≤ d ∧ (d < n ∨ (n = 0 ∧ d = 0)) := by
  unfold Shared.maybe_wrap_dim at h
  by_cases h1 : n ≤ 0
  · by_cases h2 : (dim < -1 ∨ (1 : Int) - 1 < dim)
    · simp only [h1, h2, if_true, not_true_eq_false, if_false, error_bind] at h
      exact absurd h.symm (ok_ne_error _ _)
    · by_cases h3 : dim < 0
      · simp only [h1, h2, h3, if_true, not_true_eq_false, if_false, pure_eq_ok, Except.ok.injEq] at h
        omega
      · simp only [h1, h2, h3, if_true, not_true_eq_false, if_false, pure_eq_ok, Except.ok.injEq] at h
        omega
  · by_cases h2 : (dim < -n ∨ n - 1 < dim)
    · simp only [h1, h2, if_true, if_false, error_bind] at h
      exact absurd h.symm (ok_ne_error _ _)
    · by_cases h3 : dim < 0
      · simp only [h1, h2, h3, if_true, if_false, pure_eq_ok, Except.ok.injEq] at h
        omega
      · simp only [h1, h2, h3, if_false, pure_eq_ok, Except.ok.injEq] at h
        omega

theorem numel_eq {F : Type} [NL.Flt F] (E : Ext F) (index : List Int) (h : ¬ (1 : Int) < len index) :
    (if len index = (1 : Int) then pyGet index 0 else .ok (1 : Int) : Res Int) = .ok (Old.multiply_integers E index) := by
  match index with
  | [] => simp [Old.multiply_integers]
  | [a] => simp [Old.multiply_integers, pyGet, pyPos]
  | a :: b :: c =>
    have := len_nonneg c
    simp only [len_cons] at h
    omega

theorem modify_const (xs : List Int) (d v : Int) (h0 : 0 ≤ d) (h1 : d < len xs) :
    pyModify xs d (fun _ => .ok v) = .ok (xs.set d.toNat v) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have h : k < xs.length := by simp only [len] at h1; omega
  simp [pyModify, pyPos, h]

theorem enum_set (xs : List Int) (d v : Int) (h0 : 0 ≤ d) :
    (pyEnum xs).map (fun p => if d = p.1 then v else p.2) = xs.set d.toNat v := by
  apply List.ext_getElem
  · simp [pyEnum]
  · intro i h1 h2
    have e : (d = (i : Int)) ↔ (d.toNat = i) := by omega
    simp [pyEnum, List.getElem_set, e]

theorem main : Prog.Statement := by
  intro F _ E self dim index
  unfold New.index_select Old.index_select
  dsimp only
  rw [wrap_step2]
  apply bind_congr_right
  intro d hd
  have hr := wrap_range E dim (len self) d (len_nonneg self) hd
  by_cases h1 : (1 : Int) < len index
  · rw [if_pos h1, if_pos h1]
  · have h2 : ¬ ¬ (d = 0 ∨ d < len self) := by omega
    rw [if_neg h1, if_neg h1, if_neg h2]
    simp only [pure_eq_ok, bind_ok_right, numel_eq E index h1, List.map_id']
    generalize Old.multiply_integers E index = v
    refine Eq.trans ?_ (foldlM_range_enum self _ (fun out p => .ok (out ++ [if d = p.1 then v else p.2])) [] ?_).symm
    · rw [foldlM_ok, foldl_append_map, enum_set self d v hr.1, List.nil_append]
      by_cases h3 : 0 < len self
      · rw [if_pos h3, modify_const self d v hr.1 (by omega)]
      · rw [if_neg h3]
        have : self = [] := len_eq_zero.mp (by have := len_nonneg self; omega)
        subst this; rfl
    · intro s i x hx _ _
      by_cases h3 : d = i
      · simp only [h3, if_true]
      · simp only [h3, if_false, hx, ok_bind]
