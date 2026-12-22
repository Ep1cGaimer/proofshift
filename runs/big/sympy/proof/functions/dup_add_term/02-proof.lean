theorem slice_all {α : Type} (f : List α) : pySlice f none none = f := by simp [pySlice]

theorem slice_to {α : Type} (f : List α) (m : Int) (h : 0 ≤ m) : pySlice f none (some m) = f.take m.toNat := by
  simp only [pySlice, pyBound, h, if_true, List.drop_zero]
  by_cases hm : m.toNat ≤ f.length
  · rw [Nat.min_eq_left hm]
  · rw [Nat.min_eq_right (by omega), List.take_length, List.take_of_length_le (by omega)]

theorem slice_from {α : Type} (f : List α) (m : Int) (h : 0 ≤ m) : pySlice f (some m) none = f.drop m.toNat := by
  simp only [pySlice, pyBound, h, if_true, List.take_length]
  by_cases hm : m.toNat ≤ f.length
  · rw [Nat.min_eq_left hm]
  · rw [Nat.min_eq_right (by omega), List.drop_length, List.drop_of_length_le (by omega)]

theorem get_in {α : Type} (xs : List α) (i : Int) (h : 0 ≤ i) (h2 : i.toNat < xs.length) : pyGet xs i = .ok (xs[i.toNat]) := by
  have : i < (xs.length : Int) := by omega
  simp [pyGet, pyPos, h, this, List.getElem?_eq_getElem h2]

theorem get_out {α : Type} (xs : List α) (i : Int) (h : 0 ≤ i) (h2 : ¬ i.toNat < xs.length) : pyGet xs i = .error .index := by
  have : ¬ i < (xs.length : Int) := by omega
  simp [pyGet, pyPos, h, this]

theorem modify_in {α : Type} (xs : List α) (i : Int) (g : α → Res α) (h : 0 ≤ i) (h2 : i.toNat < xs.length) :
    pyModify xs i g = (g xs[i.toNat] >>= fun y => .ok (xs.set i.toNat y)) := by
  have : i < (xs.length : Int) := by omega
  simp [pyModify, pyPos, h, this, List.getElem?_eq_getElem h2]

theorem modify_out {α : Type} (xs : List α) (i : Int) (g : α → Res α) (h : 0 ≤ i) (h2 : ¬ i.toNat < xs.length) :
    pyModify xs i g = .error .index := by
  have : ¬ i < (xs.length : Int) := by omega
  simp [pyModify, pyPos, h, this]

theorem main : Prog.Statement := by
  intro F _ E f c i K
  unfold New.dup_add_term New._dup_add_term_ints Old.dup_add_term
  by_cases hc : c = 0
  · simp [hc]
  · by_cases hn : len f ≤ i
    · have h1 : ¬ i = len f - 1 := by omega
      simp only [hc, hn, h1, not_false_eq_true, not_true_eq_false, if_true, if_false, pure_eq_ok, ok_bind]
    · have hl : len f = (f.length : Int) := rfl
      simp only [hc, hn, not_false_eq_true, not_true_eq_false, if_false, pure_eq_ok, ok_bind, slice_all, bind_ok_right]
      have hp : 0 ≤ len f - i - 1 := by omega
      by_cases hk : (len f - i - 1).toNat < f.length
      · rw [modify_in _ _ _ hp hk, get_in _ _ hp hk]
        simp only [ok_bind]
        rw [List.set_eq_take_append_cons_drop, if_pos hk]
        by_cases h1 : i = len f - 1
        · have h0 : len f - i - 1 = 0 := by omega
          have h00 : (0 : Int).toNat < f.length := by rw [h0] at hk; exact hk
          simp only [if_pos h1]
          rw [get_in f 0 (by omega) h00, slice_from _ _ (by omega)]
          simp only [ok_bind, h0]
          simp
        · simp only [if_neg h1]
          rw [slice_from _ _ (by omega), slice_to _ _ hp]
          have : (len f - i - 1 + 1).toNat = (len f - i - 1).toNat + 1 := by omega
          rw [this]
          simp
      · rw [modify_out _ _ _ hp hk, get_out _ _ hp hk]
        by_cases h1 : i = len f - 1
        · have h0 : len f - i - 1 = 0 := by omega
          rw [h0] at hk
          simp only [if_pos h1]
          rw [get_out f 0 (by omega) hk]
          simp
        · simp [h1]
