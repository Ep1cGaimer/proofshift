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

theorem old_first (xs : List Int) (k : Nat) (hk : k ≤ xs.length) :
    List.foldlM (m := Res) (fun r i => pyGet xs i >>= fun u => .ok (r ++ [u])) [] ((List.range k).map (fun j : Nat => (0 : Int) + (j : Int)))
      = .ok (xs.take k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < xs.length := by omega
    rw [List.range_succ, List.map_append, List.foldlM_append, ih (by omega)]
    simp only [List.map_cons, List.map_nil, ok_bind, foldlM_cons, foldlM_nil, Int.zero_add, pyGet_nat, List.getElem?_eq_getElem hlt]
    simp

theorem new_loop (xs o r : List Int) (u : Int) :
    xs.foldl (fun (s : List Int × List Int × Int) size => (s.1 ++ [size], s.2.1 ++ [if (0 : Int) < s.2.2 then size else 1], s.2.2 - 1)) (o, r, u)
      = (o ++ xs, r ++ xs.take u.toNat ++ List.replicate (xs.length - u.toNat) 1, u - xs.length) := by
  induction xs generalizing o r u with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    by_cases h : 0 < u
    · have e : u.toNat = (u - 1).toNat + 1 := by omega
      simp only [h, if_true, e, List.take_succ_cons, List.length_cons, Nat.add_sub_add_right, List.append_assoc, List.cons_append, List.nil_append]
      simp only [Prod.mk.injEq, true_and]
      omega
    · have e : u.toNat = 0 := by omega
      have e' : (u - 1).toNat = 0 := by omega
      simp only [h, if_false, e, e', List.take_zero, List.length_cons, Nat.sub_zero, List.append_assoc, List.cons_append, List.nil_append, List.replicate_succ]
      simp only [Prod.mk.injEq, true_and]
      omega

theorem copy_eq {F : Type} [NL.Flt F] (E : Ext F) (xs : List Int) : Old._copy E xs = xs := by
  simp only [Old._copy]
  exact (foldl_append_map (fun x : Int => x) xs []).trans (by simp)

theorem main : Prog.Statement := by
  intro F _ E input ns
  unfold New.native_layer_norm Old.native_layer_norm
  dsimp only
  by_cases h : len input - len ns < 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    have hk : (len input - len ns - 0).toNat ≤ input.length := by
      have := len_nonneg ns
      simp only [len] at *; omega
    have e1 := old_first input (len input - len ns - 0).toNat hk
    have e2 := new_loop input [] [] (len input - len ns)
    have e3 := fun acc : List Int => foldl_append_map (fun _ : Int => (1 : Int)) (pyRange (len input - len ns) (len input)) acc
    have e4 : (pyRange (len input - len ns) (len input)).length = input.length - (len input - len ns).toNat := by
      have := len_nonneg ns
      simp only [pyRange, List.length_map, List.length_range, len] at *; omega
    simp only [pure_eq_ok, copy_eq]
    rw [e2]
    simp only [pyRange] at e1 e3 e4 ⊢
    rw [e1]
    simp only [ok_bind, e3, List.map_const', e4, Int.sub_zero, List.nil_append]
