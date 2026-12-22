theorem while_bind {σ τ ρ β : Type} {f : σ → Res (Step σ ρ)} {g : τ → Res (Step τ ρ)} (R Q : σ → τ → Prop) (s : σ) (t : τ)
    {k1 : σ ⊕ ρ → Res β} {k2 : τ ⊕ ρ → Res β}
    (h0 : R s t) (step : ∀ s t, R s t → Match R Q Eq (f s) (g t))
    (hk : ∀ s t, Q s t → k1 (.inl s) = k2 (.inl t)) (hr : ∀ r, k1 (.inr r) = k2 (.inr r)) :
    (whileStep f s >>= k1) = (whileStep g t >>= k2) := by
  rcases whileStep_rel R Q s t h0 step with ⟨s', t', a, b, c⟩ | ⟨r, a, b⟩ | ⟨e, a, b⟩
  · rw [a, b, ok_bind, ok_bind]; exact hk _ _ c
  · rw [a, b, ok_bind, ok_bind]; exact hr r
  · rw [a, b]; rfl

theorem sign2 {F : Type} [NL.Flt F] (E : Ext F) (a : Int) : (Old._sign E a).2 = (Int.natAbs a : Int) := by
  unfold Old._sign
  by_cases h : a < 0
  · rw [if_pos h]; simp only []; omega
  · rw [if_neg h]; simp only []; omega

theorem sign1 {F : Type} [NL.Flt F] (E : Ext F) (a : Int) (ha : ¬ a = 0) (x : Int) :
    x * (Old._sign E a).1 = if 0 < a then x else -x := by
  unfold Old._sign
  by_cases h : a < 0
  · rw [if_pos h, if_neg (by omega)]; simp only []; omega
  · rw [if_neg h, if_pos (by omega)]; simp only []; omega

theorem lin (M N x y r s g h q : Int) (h5 : M * x + N * y = g) (h6 : M * r + N * s = h) :
    M * (x - q * r) + N * (y - q * s) = g - h * q := by
  have e1 : M * (q * r) = M * r * q := by rw [Int.mul_comm q r, Int.mul_assoc]
  have e2 : N * (q * s) = N * s * q := by rw [Int.mul_comm q s, Int.mul_assoc]
  rw [← h5, ← h6, Int.mul_sub, Int.mul_sub, e1, e2, Int.add_mul]
  omega

theorem main : Prog.Statement := by
  intro F _ E a b
  unfold New.gcdext Old.gcdext
  by_cases h : (¬(¬(a = (0 : Int)))) ∨ (¬(¬(b = (0 : Int))))
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    have ha : ¬ a = 0 := by omega
    have hb : ¬ b = 0 := by omega
    have hN : (Int.natAbs b : Int) ≠ 0 := by omega
    simp only [pure_eq_ok, bind_ok_right, sign2, sign1 E a ha, sign1 E b hb]
    refine while_bind
      (fun (s : Int × Int × Int × Int) (t : Int × Int × Int × Int × Int × Int) =>
        s.1 = t.1 ∧ s.2.1 = t.2.1 ∧ s.2.2.1 = t.2.2.1 ∧ s.2.2.2 = t.2.2.2.1 ∧
        (Int.natAbs a : Int) * t.2.2.1 + (Int.natAbs b : Int) * t.2.2.2.2.1 = t.1 ∧
        (Int.natAbs a : Int) * t.2.2.2.1 + (Int.natAbs b : Int) * t.2.2.2.2.2 = t.2.1)
      (fun (s : Int × Int × Int × Int) (t : Int × Int × Int × Int × Int × Int) =>
        s.1 = t.1 ∧ s.2.2.1 = t.2.2.1 ∧
        (Int.natAbs a : Int) * t.2.2.1 + (Int.natAbs b : Int) * t.2.2.2.2.1 = t.1)
      _ _ ⟨rfl, rfl, rfl, rfl, by simp, by simp⟩ ?_ ?_ (fun r => nomatch r)
    · intro s t hR
      obtain ⟨g, h, x, r⟩ := s
      obtain ⟨g', h', x', r', y, s⟩ := t
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hR
      simp only at h1 h2 h3 h4 h5 h6
      subst h1 h2 h3 h4
      by_cases hz : h = 0
      · simp only [hz, not_true_eq_false, if_false]
        exact .stop ⟨rfl, rfl, h5⟩
      · simp only [hz, not_false_eq_true, if_true, pyFloorDiv, pyMod, if_false, ok_bind]
        exact .next ⟨rfl, rfl, rfl, rfl, h6, by simp only []; rw [lin _ _ _ _ _ _ _ _ _ h5 h6, Int.fmod_def]⟩
    · intro s t hQ
      obtain ⟨q1, q2, q3⟩ := hQ
      have e : s.1 - (Int.natAbs a : Int) * s.2.2.1 = (Int.natAbs b : Int) * t.2.2.2.2.1 := by
        rw [q1, q2, ← q3]; omega
      have d : pyFloorDiv (s.1 - (Int.natAbs a : Int) * s.2.2.1) (Int.natAbs b : Int) = .ok t.2.2.2.2.1 := by
        rw [e]; unfold pyFloorDiv; rw [if_neg hN, Int.mul_fdiv_cancel_left _ hN]
      rw [q1, q2] at d
      simp only [q1, q2, d, ok_bind]
