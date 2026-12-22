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

theorem main : Prog.Statement := by
  intro F _ E self dim keepdim
  unfold New._reduce_along_dim Old._reduce_along_dim
  dsimp only
  rw [wrap_step]
  apply bind_congr_right
  intro d _
  simp only [pure_eq_ok]
  apply congrArg Except.ok
  apply foldl_congr
  rintro out ⟨i, size⟩ _
  by_cases h1 : i = d <;> cases keepdim <;> simp [h1]
