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

open Prog in
theorem strip_fast {F : Type} [Flt F] (E : Ext F) (h : List Int) (hh : h.length ≠ 0) :
    (pyGet h 0 >>= fun u => if ¬(u = (0 : Int)) then .ok h else Shared.gf_strip E h) = Shared.gf_strip E h := by
  have h0 : (0 : Int).toNat < h.length := by simp; omega
  have hl : ¬ len h = 0 := by simp [len]; intro h'; simp [h'] at hh
  rw [get_in h 0 (by omega) h0, ok_bind]
  by_cases hz : h[(0 : Int).toNat] = 0
  · simp only [hz, not_true_eq_false, if_false]
  · unfold Shared.gf_strip
    simp only [hz, hl, get_in h 0 (by omega) h0, not_false_eq_true, not_true_eq_false, if_true, if_false, ok_bind, pure_eq_ok, decide_true]

theorem mapM_oks {α β : Type} (g : α → β) (xs : List α) : List.mapM (m := Res) (fun a => (Except.ok (g a) : Res β)) xs = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [mapM_cons', ih]; rfl

theorem fold_max_ge (xs : List Int) : ∀ s : Int, s ≤ xs.foldl max s ∧ ∀ x ∈ xs, x ≤ xs.foldl max s := by
  induction xs with
  | nil => intro s; simp
  | cons y ys ih =>
    intro s
    have h := ih (max s y)
    refine ⟨by simp only [List.foldl_cons]; omega, ?_⟩
    intro x hx
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact h.2 x hx

theorem max_ge (xs : List Int) (n : Int) (h : pyMaxInts xs = .ok n) : ∀ x ∈ xs, x ≤ n := by
  cases xs with
  | nil => simp
  | cons y ys =>
    simp only [pyMaxInts, Except.ok.injEq] at h
    subst h
    have h := fold_max_ge ys y
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact h.2 x hx

theorem dict_mem (f : Dict Int Int) (k : Int) (h : k ∈ List.map Prod.fst f) : ∃ v, dictGet? f k = some v := by
  induction f with
  | nil => simp at h
  | cons a f ih =>
    obtain ⟨k', v⟩ := a
    by_cases hk : k' = k
    · exact ⟨v, by simp [dictGet?, hk]⟩
    · simp only [List.map_cons, List.mem_cons] at h
      rcases h with h | h
      · exact absurd h.symm hk
      · obtain ⟨w, hw⟩ := ih h
        exact ⟨w, by simp [dictGet?, hk, hw]⟩

theorem dict_not_mem (f : Dict Int Int) (k : Int) (h : ¬ k ∈ List.map Prod.fst f) : dictGet? f k = none := by
  induction f with
  | nil => rfl
  | cons a f ih =>
    obtain ⟨k', v⟩ := a
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hk : ¬ k' = k := fun e => h.1 e.symm
    simp [dictGet?, hk, ih h.2]

theorem loop (f : Dict Int Int) (p n : Int) (N : Nat) (hN : (N : Int) = n + 1) (hp : ¬ p = 0) (ks : List Int) :
    (∀ k ∈ ks, k ≤ n ∧ k ∈ List.map Prod.fst f) → ∀ c : Nat → Int,
    List.foldlM (m := Res) (fun (h : List Int) (k : Int) =>
        if (0 : Int) ≤ k then (dictGet f k >>= fun a => pyMod a p >>= fun v => pyModify h (n - k) (fun _ => .ok v)) else .ok h)
      ((List.range N).map c) ks =
    .ok ((List.range N).map (fun j : Nat => if (n - (j : Int)) ∈ ks then Int.fmod ((dictGet? f (n - (j : Int))).getD 0) p else c j)) := by
  induction ks with
  | nil => intro _ c; simp
  | cons k ks ih =>
    intro hks c
    have hk := hks k (by simp)
    have ih' := ih (fun k' h' => hks k' (by simp [h']))
    rw [foldlM_cons]
    by_cases h0 : (0 : Int) ≤ k
    · obtain ⟨v, hv⟩ := dict_mem f k hk.2
      rw [if_pos h0]
      simp only [dictGet, hv, pyMod, if_neg hp, ok_bind]
      rw [modify_in _ _ _ (by omega) (by simp; omega)]
      simp only [ok_bind]
      have e : ((List.range N).map c).set (n - k).toNat (Int.fmod v p) =
          (List.range N).map (fun j : Nat => if j = (n - k).toNat then Int.fmod v p else c j) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_set, List.getElem_map, List.getElem_range]
          by_cases hi : i = (n - k).toNat
          · simp [hi]
          · have hi' : ¬ (n - k).toNat = i := fun e => hi e.symm
            simp [hi, hi']
      rw [e]
      simp only [dictGet, pyMod, if_neg hp, ok_bind] at ih'
      rw [ih']
      congr 1
      apply List.map_congr_left
      intro j hj
      by_cases hm : n - (j : Int) ∈ ks
      · simp [hm]
      · by_cases hj2 : n - (j : Int) = k
        · have : j = (n - k).toNat := by omega
          simp only [hm, hj2, if_false, if_pos this, List.mem_cons, true_or, if_true, hv, Option.getD_some, ite_self]
        · have : ¬ j = (n - k).toNat := by omega
          simp only [hm, hj2, if_false, if_neg this, List.mem_cons, or_self]
    · rw [if_neg h0, ok_bind, ih']
      congr 1
      apply List.map_congr_left
      intro j hj
      have : ¬ n - (j : Int) = k := by have := List.mem_range.mp hj; omega
      simp only [List.mem_cons, this, false_or]

theorem main : Prog.Statement := by
  intro F _ E f p K
  unfold New.gf_from_dict Old.gf_from_dict Old.gf_trunc
  simp only [pure_eq_ok, bind_ok_right]
  apply bind_congr_right
  intro n hn
  have hmax := max_ge _ _ hn
  have hr : pyRangeStep n (-1) (-1) = .ok ((List.range (n + 1).toNat).map (fun k : Nat => n - (k : Int))) := by
    have e : ((n - -1 + (- -1) - 1) / (- -1) : Int) = n + 1 := by simp only [Int.neg_neg, Int.ediv_one]; omega
    simp only [pyRangeStep, e]
    have e2 : (fun k : Nat => n + (k : Int) * (-1)) = (fun k : Nat => n - (k : Int)) := by funext k; omega
    rw [e2]
    simp
  rw [hr, ok_bind]
  by_cases hneg : n < 0
  · have : (n + 1).toNat = 0 := by omega
    simp [this, hneg, Shared.gf_strip, mapM_nil']
  · simp only [if_neg hneg]
    obtain ⟨M, hM⟩ : ∃ M, (n + 1).toNat = M + 1 := ⟨n.toNat, by omega⟩
    by_cases hp : p = 0
    · rw [hM, List.range_succ_eq_map, List.map_cons, foldlM_cons]
      simp [pyMod, hp]
    · have h1 := loop f p n (n + 1).toNat (by omega) hp (List.map Prod.fst f) (fun k hk => ⟨hmax k hk, hk⟩) (fun _ => 0)
      have hz : pyMod 0 p = .ok 0 := by simp [pyMod, hp]
      have hrep : List.replicate (n + 1).toNat (0 : Int) = (List.range (n + 1).toNat).map (fun _ => (0 : Int)) := by
        apply List.ext_getElem <;> simp
      rw [hz, ok_bind, hrep, h1, ok_bind]
      have hc : (List.range (n + 1).toNat).map (fun j : Nat => if (n - (j : Int)) ∈ List.map Prod.fst f then Int.fmod ((dictGet? f (n - (j : Int))).getD 0) p else 0)
          = (List.range (n + 1).toNat).map (fun j : Nat => Int.fmod ((dictGet? f (n - (j : Int))).getD 0) p) := by
        apply List.map_congr_left
        intro j _
        by_cases hm : (n - (j : Int)) ∈ List.map Prod.fst f
        · rw [if_pos hm]
        · rw [if_neg hm, dict_not_mem f _ hm]; simp
      rw [hc, strip_fast E _ (by simp; omega)]
      simp only [pyMod, if_neg hp, ok_bind]
      rw [foldlM_ok, foldl_append_map, ok_bind, mapM_oks, ok_bind]
      simp only [List.nil_append, List.map_map]
      congr 1
      apply List.map_congr_left
      intro j _
      simp [Function.comp]
