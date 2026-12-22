theorem get0 {α : Type} (x : α) (xs : List α) : pyGet (x :: xs) 0 = .ok x := by
  simp [pyGet, pyPos]

theorem lenne {α : Type} (xs : List α) : (len xs + 1 = 0) = False := by
  have := len_nonneg xs
  simp; omega

theorem mapM_pure {α β : Type} (g : α → β) (xs : List α) :
    List.mapM (m := Res) (fun x => .ok (g x)) xs = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [mapM_cons', ih]; rfl

theorem mapM_all_ok {α β : Type} {f : α → Res β} (g : α → β) (xs : List α) (h : ∀ x ∈ xs, f x = .ok (g x)) :
    List.mapM (m := Res) f xs = .ok (xs.map g) := by
  rw [mapM_congr xs h, mapM_pure]

theorem pyGet_lt {α : Type} (xs : List α) (k : Nat) (h : k < xs.length) : pyGet xs (k : Int) = .ok xs[k] := by
  have h1 : (0 : Int) ≤ (k : Int) := by omega
  have h2 : (k : Int) < (xs.length : Int) := by omega
  simp [pyGet, pyPos, h]

theorem pyGet_mid {α : Type} (A : List α) (t : α) (T : List α) : pyGet (A ++ t :: T) (len A) = .ok t := by
  have h : A.length < (A ++ t :: T).length := by simp
  have := pyGet_lt (A ++ t :: T) A.length h
  simpa [len] using this

theorem pyModify_mid {α : Type} (A : List α) (t : α) (T : List α) (f : α → Res α) :
    pyModify (A ++ t :: T) (len A) f = (f t >>= fun y => .ok (A ++ y :: T)) := by
  have h1 : (0 : Int) ≤ (A.length : Int) := by omega
  have h2 : (A.length : Int) < ((A ++ t :: T).length : Int) := by simp; omega
  have hp : pyPos (A ++ t :: T).length (len A) = some A.length := by
    unfold pyPos len
    rw [if_pos h1, if_pos h2]; simp
  have hs : ∀ y, (A ++ t :: T).set A.length y = A ++ y :: T := by
    intro y; induction A with
    | nil => rfl
    | cons a A ih => simp
  have hg : (A ++ t :: T)[A.length]? = some t := by simp
  unfold pyModify
  rw [hp]
  simp only [hg, hs, pure_eq_ok]

theorem fold_upd_app {β : Type} {F : (List Int × Int) → β → Res (List Int × Int)} (op : Int → β → Int)
    (hF : ∀ A t T b, F (A ++ t :: T, len A) b = .ok (A ++ op t b :: T, len A + 1)) (G : List β) :
    ∀ (A T : List Int), T.length = G.length →
      List.foldlM (m := Res) F (A ++ T, len A) G = .ok (A ++ (List.zip T G).map (fun p => op p.1 p.2), len A + len G) := by
  induction G with
  | nil =>
    intro A T h
    cases T with
    | nil => simp
    | cons t T => simp at h
  | cons b G ih =>
    intro A T h
    cases T with
    | nil => simp at h
    | cons t T =>
      rw [foldlM_cons, hF, ok_bind]
      have h' : T.length = G.length := by simpa using h
      have := ih (A ++ [op t b]) T h'
      simp only [List.append_assoc, List.singleton_append, len_append, len_cons, len_nil, Int.zero_add] at this
      rw [this]
      simp only [List.zip_cons_cons, List.map_cons, len_cons]
      congr 2
      omega

theorem slice_to {α : Type} (xs : List α) (k : Int) (h0 : 0 ≤ k) (h : k ≤ len xs) :
    pySlice xs none (some k) = xs.take k.toNat := by
  unfold len at h
  have : min k.toNat xs.length = k.toNat := by omega
  simp [pySlice, pyBound, h0, this]

theorem slice_from {α : Type} (xs : List α) (k : Int) (h0 : 0 ≤ k) (h : k ≤ len xs) :
    pySlice xs (some k) none = xs.drop k.toNat := by
  unfold len at h
  have : min k.toNat xs.length = k.toNat := by omega
  simp [pySlice, pyBound, h0, this]

theorem slice_all {α : Type} (xs : List α) : pySlice xs none none = xs := by simp [pySlice]

theorem fold_upd {β : Type} {F : (List Int × Int) → β → Res (List Int × Int)} (op : Int → β → Int)
    (hF : ∀ A t T b, F (A ++ t :: T, len A) b = .ok (A ++ op t b :: T, len A + 1)) (G : List β)
    (xs : List Int) (k : Int) (h0 : 0 ≤ k) (h : k + len G = len xs) :
    List.foldlM (m := Res) F (xs, k) G =
      .ok (xs.take k.toNat ++ (List.zip (xs.drop k.toNat) G).map (fun p => op p.1 p.2), k + len G) := by
  unfold len at h
  have hk : len (xs.take k.toNat) = k := by simp [len]; omega
  have := fold_upd_app op hF G (xs.take k.toNat) (xs.drop k.toNat) (by simp; omega)
  rw [List.take_append_drop, hk] at this
  exact this

theorem mapM_idx {F : Int → Res Int} (op : Int → Int → Int) (t g : List Int) (m : Int) (ht : len t = m) (hg : len g = m)
    (hF : ∀ i a b, pyGet t i = .ok a → pyGet g i = .ok b → F i = .ok (op a b)) :
    List.mapM (m := Res) F (pyRange 0 m) = .ok ((List.zip t g).map (fun p => op p.1 p.2)) := by
  unfold len at ht hg
  have e : ∀ i ∈ pyRange 0 m, F i = .ok (op (t.getD i.toNat 0) (g.getD i.toNat 0)) := by
    intro i hi
    simp only [pyRange, List.mem_map, List.mem_range] at hi
    obtain ⟨k, hk, rfl⟩ := hi
    have k1 : k < t.length := by omega
    have k2 : k < g.length := by omega
    have e0 : (0 : Int) + (k : Int) = (k : Int) := by omega
    rw [e0]
    rw [hF _ _ _ (pyGet_lt t k k1) (pyGet_lt g k k2)]
    simp [k1, k2]
  rw [mapM_all_ok _ _ e]
  congr 1
  apply List.ext_getElem
  · simp [pyRange]; omega
  · intro i h1 h2
    simp [pyRange] at h1 h2 ⊢
    have k1 : i < t.length := by omega
    have k2 : i < g.length := by omega
    simp [k1, k2]

theorem main : Prog.Statement := by
  intro F _ E f g K
  unfold New.dup_sub Old.dup_sub New._dup_sub_ints
  simp only [pure_eq_ok, bind_ok_right, Old.dup_neg, Old.dup_degree_for0]
  by_cases hf : len f = 0
  · simp [hf]
  by_cases hg : len g = 0
  · simp [hf, hg]
  have pf := len_nonneg f
  have pg := len_nonneg g
  simp only [hf, hg, not_false_eq_true, not_true_eq_false, if_false]
  by_cases hnm : len f = len g
  · have h1 : len f - 1 = len g - 1 := by omega
    have h1' := eq_true h1
    simp only [if_pos hnm, h1', if_true]
    rw [mapM_idx (fun a b => a - b) f g (len f) rfl hnm.symm
      (by intro i a b ha hb; simp only [ha, hb, ok_bind])]
    simp only [ok_bind]
    cases f with
    | nil => simp at hf
    | cons a f =>
      cases g with
      | nil => simp at hg
      | cons b g =>
        simp only [List.zip_cons_cons, List.map_cons, get0, ok_bind]
        by_cases hx : a - b = 0
        · simp only [hx, not_true_eq_false, if_false]
        · simp [Shared.dup_strip, get0, lenne, hx]
  · have h1 : ¬ (len f - 1 = len g - 1) := by omega
    have h1' := eq_false h1
    simp only [if_neg hnm, h1', if_false]
    by_cases hlt : len g < len f
    · have h2 : len g - 1 < len f - 1 := by omega
      have hk : ((len f - 1 - (len g - 1)).natAbs : Int) = len f - len g := by omega
      have k0 : 0 ≤ len f - len g := by omega
      have k1 : len f - len g ≤ len f := by omega
      simp only [hlt, h2, if_true, hk, slice_to _ _ k0 k1, slice_from _ _ k0 k1, slice_all]
      by_cases h8 : 8 < len g
      · rw [if_pos h8]
        rw [mapM_idx (fun a b => a - b) (f.drop (len f - len g).toNat) g (len g) (by simp [len] at *; omega) rfl
          (by intro i a b ha hb; simp only [ha, hb, ok_bind])]
        rfl
      · rw [if_neg h8]
        rw [fold_upd (fun a b => a - b) (by
          intro A t T b
          simp only [pyModify_mid, pyGet_mid, ok_bind]) g f _ k0 (by omega)]
        rfl
    · have h2 : ¬ (len g - 1 < len f - 1) := by omega
      have hk : ((len f - 1 - (len g - 1)).natAbs : Int) = len g - len f := by omega
      have k0 : 0 ≤ len g - len f := by omega
      have k1 : len g - len f ≤ len g := by omega
      simp only [hlt, h2, if_false, hk, slice_to _ _ k0 k1, slice_from _ _ k0 k1]
      by_cases h8 : 8 < len f
      · rw [if_pos h8]
        rw [mapM_idx (fun a b => a - b) f (g.drop (len g - len f).toNat) (len f) rfl (by simp [len] at *; omega)
          (by intro i a b ha hb; simp only [ha, hb, ok_bind])]
        rfl
      · rw [if_neg h8]
        rw [fold_upd (fun a b => a + b) (by
          intro A t T b
          simp only [pyModify_mid, pyGet_mid, ok_bind]) f (g.map (fun b => -b)) _ k0 (by simp only [len_map]; omega)]
        simp only [ok_bind]
        rw [← List.map_take, ← List.map_drop]
        congr 2
        apply List.ext_getElem
        · simp; omega
        · intro i h1 h2
          simp
          omega
