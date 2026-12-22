/-- The loop over a window, by position, is a loop over its items. -/
theorem window_sum (kg : List Int32) (a b : Int32) (ha : 0 ≤ Machine.toInt a) (hb : Machine.toInt b ≤ len kg) :
    List.foldlM (m := Res) (fun s j => idx .ub kg (Machine.toInt (conv j : UInt64)) >>= fun x => cAdd s x) 0 (mRange a b) =
      List.foldlM (m := Res) cAdd 0 ((kg.drop (Machine.toInt a).toNat).take (Machine.toInt b - Machine.toInt a).toNat) :=
  foldlM_window .ub kg cAdd 0 a b (fun j => Machine.toInt (conv j : UInt64)) ha hb
    fun j hj => toInt_conv_i32_u64 (by have := (mem_mRange hj).1; omega)

theorem item (kg : List Int32) (i : Int32) (k : Nat) (hi : Machine.toInt i = k) (hk : k < kg.length) :
    idx .ub kg (Machine.toInt (conv i : UInt64)) = .ok kg[k] := by
  rw [toInt_conv_i32_u64 (by omega), hi, idx_eq_ok hk]

theorem main : Prog.Statement := by
  intro F _ E kg window hlen hub
  unfold New.moving_load Old.moving_load at *
  simp only [pure_eq_ok, bind_ok_right] at *
  have hn := size_as_int_le kg hlen
  generalize (conv (Machine.ofInt (len kg) : UInt64) : Int32) = n at hn hub ⊢
  have z0 : Machine.toInt (0 : Int32) = 0 := rfl
  have z1 : Machine.toInt (1 : Int32) = 1 := rfl
  cases h1 : cSub n window with
  | error e => rfl
  | ok u =>
    simp only [h1, ok_bind] at hub ⊢
    cases h2 : cAdd u 1 with
    | error e => rfl
    | ok count =>
      simp only [h2, ok_bind] at hub ⊢
      have e1 := (cSub_ok_iff.mp h1).2.2
      have e2 := (cAdd_ok_iff.mp h2).2.2
      have bn := i32_bounds n
      have bw := i32_bounds window
      have bc := i32_bounds count
      -- The end of a window that starts before `count`.
      have hend : ∀ i ∈ mRange 0 count, ∃ e, cAdd i window = .ok e ∧ Machine.toInt e = Machine.toInt i + Machine.toInt window := by
        intro i hi
        have := mem_mRange hi
        exact cAdd_i32 (by omega) (by omega)
      by_cases hw : window ≤ 0
      · have hw' : Machine.toInt window ≤ 0 := Int32.le_iff_toInt_le.mp hw
        simp only [hw, ite_true]
        rw [← foldlM_ok]
        apply foldlM_congr
        intro out i hi
        obtain ⟨e, he, hee⟩ := hend i hi
        rw [he, ok_bind, mRange_empty (by omega)]
        rfl
      · have hw' : ¬ Machine.toInt window ≤ 0 := fun h => hw (Int32.le_iff_toInt_le.mpr h)
        simp only [hw, ite_false]
        by_cases hc : count ≤ 0
        · have hc' : Machine.toInt count ≤ 0 := Int32.le_iff_toInt_le.mp hc
          simp only [hc, ite_true]
          rw [mRange_empty (by omega)]
          rfl
        · have hc' : ¬ Machine.toInt count ≤ 0 := fun h => hc (Int32.le_iff_toInt_le.mpr h)
          simp only [hc, ite_false]
          have slide := foldlM_sliding (· = .ub)
            (fun i => cAdd i window >>= fun e => List.foldlM (m := Res) (fun s j => idx .ub kg (Machine.toInt (conv j : UInt64)) >>= fun x => cAdd s x) 0 (mRange i e))
            (fun s j => cSub j 1 >>= fun a => idx .ub kg (Machine.toInt (conv a : UInt64)) >>= fun x => cSub s x >>= fun s =>
              cSub window 1 >>= fun b => cAdd j b >>= fun b => idx .ub kg (Machine.toInt (conv b : UInt64)) >>= fun y => cAdd s y)
            (fun (out : List Int32) s => .ok (out ++ [s])) [] 0 1 count (by omega) (by omega)
            (by
              intro i j s hi hj hjc hW
              -- Both windows as lists: they share everything but the first and the last item.
              have hlen' : len kg = (kg.length : Int) := rfl
              have hk : (Machine.toInt i).toNat < kg.length := by omega
              have hl : (Machine.toInt i).toNat + (Machine.toInt window).toNat < kg.length := by omega
              obtain ⟨w, hwin⟩ : ∃ w : Nat, (Machine.toInt window).toNat = w + 1 := ⟨(Machine.toInt window).toNat - 1, by omega⟩
              obtain ⟨e, he, hee⟩ := hend i (mem_mRange_of (by omega) (by omega))
              obtain ⟨f, hf, hfe⟩ := hend j (mem_mRange_of (by omega) (by omega))
              rw [he, ok_bind, window_sum _ _ _ (by omega) (by omega)] at hW
              rw [hf, ok_bind, window_sum _ _ _ (by omega) (by omega)]
              have t1 : (Machine.toInt e - Machine.toInt i).toNat = w + 1 := by omega
              have t2 : (Machine.toInt f - Machine.toInt j).toNat = w + 1 := by omega
              have t3 : (Machine.toInt j).toNat = (Machine.toInt i).toNat + 1 := by omega
              rw [t1, List.drop_eq_getElem_cons hk, List.take_succ_cons] at hW
              rw [t2, t3, List.take_succ_eq_append_getElem (by simp; omega), List.getElem_drop]
              cases hW' : List.foldlM (m := Res) cAdd 0 (List.take w (List.drop ((Machine.toInt i).toNat + 1) kg) ++ [kg[(Machine.toInt i).toNat + 1 + w]]) with
              | error e => exact .inl ⟨e, foldlM_error (· = .ub) _ _ (fun s x _ e he => checked_error he) hW', rfl⟩
              | ok s' =>
                right
                obtain ⟨t, ht1, ht2⟩ := cAdd_slide z0 hW hW'
                obtain ⟨a, ha, hae⟩ := cSub_i32 (a := j) (b := 1) (by omega) (by omega)
                obtain ⟨b, hb, hbe⟩ := cSub_i32 (a := window) (b := 1) (by omega) (by omega)
                obtain ⟨c, hc, hce⟩ := cAdd_i32 (a := j) (b := b) (by omega) (by omega)
                rw [ha, ok_bind, item kg a _ (by omega) hk, ok_bind, ht1, ok_bind, hb, ok_bind, hc, ok_bind,
                  item kg c ((Machine.toInt i).toNat + 1 + w) (by omega) (by omega), ok_bind, ht2])
          rcases slide with ⟨e, rfl, he⟩ | h
          · exact absurd (by simpa only [bind_assoc] using he) hub
          · simp only [bind_assoc] at h
            have h0 : cAdd 0 window = .ok window := cAdd_ok_iff.mpr ⟨by simp only [Machine.lo]; omega, by simp only [Machine.hi]; omega, by omega⟩
            rw [h, h0]
            rfl
