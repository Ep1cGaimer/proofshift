/-- The loop over a window, by position, is a loop over its items. -/
theorem window_sum (kg : List Int32) (a b : Int32) (ha : 0 ≤ Machine.toInt a) (hb : Machine.toInt b ≤ len kg) :
    List.foldlM (m := Res) (fun s j => idx .index kg (Machine.toInt j) >>= fun x => .ok (s + x)) 0 (mRange a b) =
      .ok (((kg.drop (Machine.toInt a).toNat).take (Machine.toInt b - Machine.toInt a).toNat).foldl (· + ·) 0) :=
  (foldlM_window .index kg (fun s x => .ok (s + x)) (0 : Int32) a b Machine.toInt ha hb fun _ _ => rfl).trans (foldlM_ok _ _ _)

theorem item (kg : List Int32) (i : Int32) (k : Nat) (hi : Machine.toInt i = k) (hk : k < kg.length) :
    idx .index kg (Machine.toInt i) = .ok kg[k] := by
  rw [hi, idx_eq_ok hk]

theorem main : Prog.Statement := by
  intro F _ E kg window hlen
  unfold New.movingLoad Old.movingLoad
  simp only [pure_eq_ok, bind_ok_right]
  have hn : Machine.toInt (Machine.ofInt (len kg) : Int32) = len kg := toInt_len (by decide) hlen
  generalize (Machine.ofInt (len kg) : Int32) = n at hn ⊢
  have hk0 : len kg = (kg.length : Int) := rfl
  have z0 : Machine.toInt (0 : Int32) = 0 := rfl
  have z1 : Machine.toInt (1 : Int32) = 1 := rfl
  generalize hcount : n - window + 1 = count
  have bc := i32_bounds count
  have bw := i32_bounds window
  by_cases hw : window ≤ 0
  · have hw' : Machine.toInt window ≤ 0 := Int32.le_iff_toInt_le.mp hw
    simp only [hw, ite_true]
    rw [← foldlM_ok]
    apply foldlM_congr
    intro out i hi
    have := mem_mRange hi
    have he : Machine.toInt (i + window) = Machine.toInt i + Machine.toInt window := toInt_add_i32 (by omega) (by omega)
    rw [mRange_empty (by omega)]
    rfl
  · have hw' : ¬ Machine.toInt window ≤ 0 := fun h => hw (Int32.le_iff_toInt_le.mpr h)
    have e1 : Machine.toInt (n - window) = Machine.toInt n - Machine.toInt window := toInt_sub_i32 (by omega) (by omega)
    have e2 : Machine.toInt count = Machine.toInt n - Machine.toInt window + 1 := by
      rw [← hcount, toInt_succ_i32 (by omega), e1]
    simp only [hw, ite_false]
    by_cases hc : count ≤ 0
    · have hc' : Machine.toInt count ≤ 0 := Int32.le_iff_toInt_le.mp hc
      simp only [hc, ite_true]
      rw [mRange_empty (by omega)]
      rfl
    · have hc' : ¬ Machine.toInt count ≤ 0 := fun h => hc (Int32.le_iff_toInt_le.mpr h)
      simp only [hc, ite_false]
      have slide := foldlM_sliding (fun _ => False)
        (fun i => List.foldlM (m := Res) (fun s j => idx .index kg (Machine.toInt j) >>= fun x => .ok (s + x)) 0 (mRange i (i + window)))
        (fun s j => idx .index kg (Machine.toInt (j + (window - 1))) >>= fun y => idx .index kg (Machine.toInt (j - 1)) >>= fun x => .ok (s + (y - x)))
        (fun (out : List Int32) s => .ok (out ++ [s])) [] 0 1 count (by omega) (by omega)
        (by
          intro i j s hi hj hjc hW
          right
          have hk : (Machine.toInt i).toNat < kg.length := by omega
          have hl : (Machine.toInt i).toNat + (Machine.toInt window).toNat < kg.length := by omega
          obtain ⟨w, hwin⟩ : ∃ w : Nat, (Machine.toInt window).toNat = w + 1 := ⟨(Machine.toInt window).toNat - 1, by omega⟩
          have hee : Machine.toInt (i + window) = Machine.toInt i + Machine.toInt window := toInt_add_i32 (by omega) (by omega)
          have hfe : Machine.toInt (j + window) = Machine.toInt j + Machine.toInt window := toInt_add_i32 (by omega) (by omega)
          rw [window_sum _ _ _ (by omega) (by omega)] at hW ⊢
          have t1 : (Machine.toInt (i + window) - Machine.toInt i).toNat = w + 1 := by omega
          have t2 : (Machine.toInt (j + window) - Machine.toInt j).toNat = w + 1 := by omega
          have t3 : (Machine.toInt j).toNat = (Machine.toInt i).toNat + 1 := by omega
          rw [t1, List.drop_eq_getElem_cons hk, List.take_succ_cons, List.foldl_cons, foldl_add_start] at hW
          rw [t2, t3, List.take_succ_eq_append_getElem (by simp; omega), List.getElem_drop, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hae : Machine.toInt (j - 1) = Machine.toInt i := by rw [toInt_sub_i32 (by omega) (by omega)]; omega
          have hbe : Machine.toInt (window - 1) = Machine.toInt window - 1 := toInt_sub_i32 (by omega) (by omega)
          have hce : Machine.toInt (j + (window - 1)) = Machine.toInt j + Machine.toInt (window - 1) := toInt_add_i32 (by omega) (by omega)
          rw [item kg _ ((Machine.toInt i).toNat + 1 + w) (by omega) (by omega), ok_bind, item kg (j - 1) _ (by omega) hk, ok_bind]
          cases hW
          congr 1
          grind)
      rcases slide with ⟨e, he, _⟩ | h
      · exact he.elim
      · have h0 : (0 : Int32) + window = window := by grind
        simp only [bind_assoc, h0] at h
        rw [h]
        rfl
