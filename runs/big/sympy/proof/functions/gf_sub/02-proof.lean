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

theorem mapM_id {α β : Type} (F : α → Res β) (xs : List α) :
    List.mapM (m := Res) F xs = List.mapM (m := Res) (fun r => r) (xs.map F) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [mapM_cons', List.map_cons, mapM_cons', ih]

theorem mapM_len {α β : Type} (F : α → Res β) (xs : List α) : ∀ ys, List.mapM (m := Res) F xs = .ok ys → ys.length = xs.length := by
  induction xs with
  | nil => intro ys h; rw [mapM_nil'] at h; cases h; rfl
  | cons x xs ih =>
    intro ys h
    rw [mapM_cons'] at h
    cases hx : F x with
    | error e => rw [hx] at h; cases h
    | ok y =>
      rw [hx, ok_bind] at h
      cases hr : List.mapM (m := Res) F xs with
      | error e => rw [hr] at h; cases h
      | ok zs => rw [hr, ok_bind] at h; cases h; simp [ih zs hr]

theorem zipR {α β γ : Type} (G : α → β → Res γ) (a : List α) (b : List β) (n : Int) (hn : n = (a.length : Int)) (hl : a.length = b.length) :
    List.mapM (m := Res) (fun i => pyGet a i >>= fun x => pyGet b i >>= fun y => G x y) (pyRange 0 n) =
      List.mapM (m := Res) (fun t => G t.1 t.2) (List.zip a b) := by
  subst hn
  rw [mapM_id, mapM_id (fun t : α × β => G t.1 t.2)]
  congr 1
  apply List.ext_getElem
  · simp [pyRange, hl]
  · intro i h1 h2
    have ha : i < a.length := by simp [pyRange] at h1; exact h1
    have e : ((0 : Int) + (i : Int)).toNat = i := by omega
    simp only [pyRange, List.getElem_map, List.getElem_range, List.getElem_zip]
    rw [get_in a _ (by omega) (by omega), get_in b _ (by omega) (by omega)]
    simp only [ok_bind, e]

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

theorem main : Prog.Statement := by
  intro F _ E f g p K
  unfold New.gf_sub Old.gf_sub
  simp only [Old.gf_neg, Old.gf_degree, pure_eq_ok, ok_bind, bind_ok_right]
  by_cases hf : len f = 0
  · by_cases hg : len g = 0 <;> simp only [hf, hg, not_true_eq_false, not_false_eq_true, if_true, if_false]
  by_cases hg : len g = 0
  · simp only [hf, hg, not_true_eq_false, not_false_eq_true, if_true, if_false]
  simp only [hf, hg, not_true_eq_false, not_false_eq_true, if_true, if_false]
  have lf : len f = (f.length : Int) := rfl
  have lg : len g = (g.length : Int) := rfl
  by_cases he : len f = len g
  · have he' : len f - 1 = len g - 1 := by omega
    simp only [eq_true he, eq_true he', if_true]
    have z := zipR (fun x y : Int => pyMod (x - y) p) f g (len f) rfl (by omega)
    rw [z]
    apply bind_congr_right
    intro h hh
    apply strip_fast
    rw [mapM_len _ _ _ hh, List.length_zip]
    omega
  · have he' : ¬ len f - 1 = len g - 1 := by omega
    simp only [eq_false he, eq_false he', if_false]
    by_cases hlt : len g < len f
    · have hlt' : len g - 1 < len f - 1 := by omega
      have hk : ((len f - 1 - (len g - 1)).natAbs : Int) = len f - len g := by omega
      simp only [eq_true hlt, eq_true hlt', if_true, hk, ok_bind]
      have z := zipR (fun x y : Int => pyMod (x - y) p) (pySlice f (some (len f - len g)) none) g (len g)
        (by rw [slice_from _ _ (by omega), List.length_drop]; omega) (by rw [slice_from _ _ (by omega), List.length_drop]; omega)
      rw [z]
    · have hlt' : ¬ len g - 1 < len f - 1 := by omega
      have hk : ((len f - 1 - (len g - 1)).natAbs : Int) = len g - len f := by omega
      simp only [eq_false hlt, eq_false hlt', if_false, hk, ok_bind]
      have z := zipR (fun x y : Int => pyMod (x - y) p) f (pySlice g (some (len g - len f)) none) (len f)
        rfl (by rw [slice_from _ _ (by omega), List.length_drop]; omega)
      rw [z]
      cases List.mapM (m := Res) (fun b => pyMod (-b) p) (pySlice g none (some (len g - len f))) <;> rfl
