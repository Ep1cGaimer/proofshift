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

theorem range_shift (a b d : Int) : pyRange (a + d) (b + d) = (pyRange a b).map (fun j => j + d) := by
  have h : (b + d - (a + d)).toNat = (b - a).toNat := by omega
  unfold pyRange
  rw [h, List.map_map]
  congr 1
  funext k
  show a + d + (k : Int) = a + (k : Int) + d
  omega

theorem range_split (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) : pyRange a c = pyRange a b ++ pyRange b c := by
  have h : (c - a).toNat = (b - a).toNat + (c - b).toNat := by omega
  unfold pyRange
  rw [h, List.range_add, List.map_append, List.map_map]
  congr 2
  funext k
  show a + (((b - a).toNat + k : Nat) : Int) = b + (k : Int)
  omega

theorem mem_range {a b i : Int} (h : i ∈ pyRange a b) : a ≤ i ∧ i < b := by
  simp only [pyRange, List.mem_map, List.mem_range] at h
  obtain ⟨k, hk, rfl⟩ := h
  omega

theorem range_nil (a b : Int) (h : b ≤ a) : pyRange a b = [] := by
  have : (b - a).toNat = 0 := by omega
  simp [pyRange, this]

theorem range_cons (a b : Int) (h : a < b) : pyRange a b = a :: pyRange (a + 1) b := by
  rw [range_split a (a + 1) b (by omega) (by omega)]
  have : (a + 1 - a).toNat = 1 := by omega
  simp [pyRange, this]

theorem mapM_idx {F : Int → Res Int} (op : Int → Int → Int) (t g : List Int) (m : Int) (ht : len t = m) (hg : len g = m)
    (hF : ∀ i a b, 0 ≤ i → pyGet t i = .ok a → pyGet g i = .ok b → F i = .ok (op a b)) :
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
    rw [hF _ _ _ (by omega) (pyGet_lt t k k1) (pyGet_lt g k k2)]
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

theorem mapM_map' {α β γ : Type} (F : β → Res γ) (φ : α → β) (xs : List α) :
    List.mapM (m := Res) F (xs.map φ) = List.mapM (m := Res) (fun x => F (φ x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, mapM_cons', mapM_cons', ih]

theorem get_succ (c : Int) (w : List Int) (i a : Int) (h0 : 0 ≤ i) (h : pyGet w i = .ok a) : pyGet (c :: w) (i + 1) = .ok a := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  by_cases hk : k < w.length
  · rw [pyGet_lt w k hk] at h
    have h2 : k + 1 < (c :: w).length := by simp; omega
    have := pyGet_lt (c :: w) (k + 1) h2
    have e : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [e] at this
    rw [this]
    simpa using h
  · exfalso
    have h3 : ¬ (k : Int) < (w.length : Int) := by omega
    simp [pyGet, pyPos, hk] at h

theorem mapM_tail (lc c : Int) (w t : List Int) (h : w.length = t.length) :
    List.mapM (m := Res) (fun j => pyGet (c :: w) j >>= fun x => pyGet (lc :: t) j >>= fun y => .ok (lc * x - c * y))
      (pyRange 1 (len (lc :: t) - 1 + 1)) = .ok ((List.zip w t).map fun p => lc * p.1 - c * p.2) := by
  have e1 : (1 : Int) = 0 + 1 := by omega
  have e2 : len (lc :: t) - 1 + 1 = len t + 1 := by simp only [len_cons]; omega
  rw [e2, show pyRange 1 (len t + 1) = pyRange (0 + 1) (len t + 1) from rfl, range_shift, mapM_map']
  exact mapM_idx (fun x y => lc * x - c * y) w t (len t) (by simp [len, h]) rfl (by
    intro i a b h0 ha hb
    rw [get_succ c w i a h0 ha, get_succ lc t i b h0 hb]
    rfl)

/-! strip -/

def strip : List Int → List Int
  | [] => []
  | x :: xs => if x = 0 then strip xs else x :: xs

theorem strip_len (xs : List Int) : (strip xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [strip]
  | cons x xs ih =>
    unfold strip
    split
    · simp; omega
    · simp

theorem strip_map (d : Int) (hd : d ≠ 0) (xs : List Int) : strip (xs.map fun x => x * d) = (strip xs).map fun x => x * d := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x = 0
    · simp [strip, hx, ih]
    · have : ¬ x * d = 0 := Int.mul_ne_zero hx hd
      simp [strip, hx, this]

def stripBody : Int → Int → Res (Step Int Empty) := fun i cf => if ¬ (cf = 0) then .ok (.stop i) else .ok (.next (i + 1))

theorem strip_loop (f : List Int) : ∀ i : Int, ∃ j : Nat, loopStep stripBody i f = .ok (.inl (i + j)) ∧ f.drop j = strip f ∧ j ≤ f.length := by
  induction f with
  | nil => intro i; exact ⟨0, by simp [loopStep], rfl, by simp⟩
  | cons x xs ih =>
    intro i
    by_cases hx : x = 0
    · obtain ⟨j, h1, h2, h3⟩ := ih (i + 1)
      refine ⟨j + 1, ?_, ?_, by simp; omega⟩
      · have hb : stripBody i x = .ok (.next (i + 1)) := by simp [stripBody, hx]
        rw [loopStep, hb]
        show loopStep stripBody (i + 1) xs = _
        rw [h1]
        congr 2
        omega
      · simp [strip, hx, h2]
    · refine ⟨0, ?_, ?_, by simp⟩
      · have hb : stripBody i x = .ok (.stop i) := by simp [stripBody, hx]
        rw [loopStep, hb]
        simp
      · simp [strip, hx]

theorem strip_ok {F : Type} [Flt F] (E : Ext F) (f : List Int) (K : Option Unit) : Shared.dup_strip E f K = .ok (strip f) := by
  cases f with
  | nil => simp [Shared.dup_strip, strip]
  | cons x xs =>
    by_cases hx : x = 0
    · obtain ⟨j, h1, h2, h3⟩ := strip_loop (x :: xs) 0
      have hl : (len (x :: xs) = 0) = False := by rw [len_cons]; exact lenne xs
      unfold Shared.dup_strip
      simp only [hl, get0, hx, ok_bind, pure_eq_ok, not_false_eq_true, not_true_eq_false, if_false, decide_false, Bool.false_eq_true]
      rw [hx] at h1 h2 h3
      change (loopStep stripBody 0 (0 :: xs) >>= _) = _
      rw [h1, ok_bind]
      show Except.ok (pySlice (0 :: xs) (some (0 + (j : Int))) none) = _
      rw [slice_from _ _ (by omega) (by unfold len; omega)]
      have : (0 + (j : Int)).toNat = j := by omega
      rw [this, h2]
    · simp [Shared.dup_strip, get0, lenne, hx, strip]

/-! the division, one row at a time -/

def stepW (lc c : Int) : List Int → List Int → List Int
  | [], W => W.map fun x => lc * x
  | _ :: _, [] => []
  | b :: t, x :: W => (lc * x - c * b) :: stepW lc c t W

def S (lc : Int) (t : List Int) : Nat → List Int → List Int × Nat
  | 0, W => (W, 0)
  | _ + 1, [] => ([], 0)
  | n + 1, c :: W => if c = 0 then S lc t n W else ((S lc t n (stepW lc c t W)).1, (S lc t n (stepW lc c t W)).2 + 1)

theorem S_le (lc : Int) (t : List Int) (n : Nat) : ∀ W, (S lc t n W).2 ≤ n := by
  induction n with
  | zero => intro W; simp [S]
  | succ n ih =>
    intro W
    cases W with
    | nil => simp [S]
    | cons c W =>
      unfold S
      split
      · have := ih W; omega
      · have := ih (stepW lc c t W); simp only; omega

theorem stepW_len (lc c : Int) (t : List Int) : ∀ W, t.length ≤ W.length → (stepW lc c t W).length = W.length := by
  induction t with
  | nil => intro W _; simp [stepW]
  | cons b t ih =>
    intro W h
    cases W with
    | nil => simp [stepW]
    | cons x W => simp at h; simp [stepW, ih W h]

theorem stepW_append (lc c : Int) (t : List Int) : ∀ (w Q : List Int), w.length = t.length →
    stepW lc c t (w ++ Q) = ((List.zip w t).map fun p => lc * p.1 - c * p.2) ++ Q.map fun x => lc * x := by
  induction t with
  | nil =>
    intro w Q h
    cases w with
    | nil => simp [stepW]
    | cons x w => simp at h
  | cons b t ih =>
    intro w Q h
    cases w with
    | nil => simp at h
    | cons x w => simp at h; simp [stepW, ih w Q h]

theorem zero_zip (lc : Int) (W : List Int) :
    (List.zip (W.map fun x => x * lc) (List.replicate W.length 0)).map (fun p => p.1 - p.2) = W.map fun x => lc * x := by
  induction W with
  | nil => rfl
  | cons x W ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ, List.zip_cons_cons, ih, Int.sub_zero, Int.mul_comm x lc]

theorem zip_step (lc c : Int) (n : Nat) (t : List Int) : ∀ W, W.length = t.length + n →
    (List.zip (W.map fun x => x * lc) ((t.map fun x => x * c) ++ List.replicate n 0)).map (fun p => p.1 - p.2) = stepW lc c t W := by
  induction t with
  | nil =>
    intro W h
    have : n = W.length := by simp at h; omega
    subst this
    simp only [List.map_nil, List.nil_append, stepW]
    exact zero_zip lc W
  | cons b t ih =>
    intro W h
    cases W with
    | nil => simp at h; omega
    | cons x W =>
      have h' : W.length = t.length + n := by simp at h; omega
      simp only [List.map_cons, List.cons_append, List.zip_cons_cons, stepW, ih W h']
      rw [Int.mul_comm x lc, Int.mul_comm b c]

/-! the original -/

theorem sub_same {F : Type} [Flt F] (E : Ext F) (x y : Int) (xs ys : List Int) (K : Unit) (h : xs.length = ys.length) :
    Old.dup_sub E (x :: xs) (y :: ys) K = .ok (strip ((List.zip (x :: xs) (y :: ys)).map fun p => p.1 - p.2)) := by
  have h1 : (len (x :: xs) = 0) = False := by rw [len_cons]; exact lenne xs
  have h2 : (len (y :: ys) = 0) = False := by rw [len_cons]; exact lenne ys
  have h3 : (len (x :: xs) - 1 = len (y :: ys) - 1) = True := eq_true (by simp [len, h])
  unfold Old.dup_sub Old.dup_degree_for0
  simp only [h1, h2, h3, strip_ok, pure_eq_ok, ok_bind, not_false_eq_true, not_true_eq_false, if_false, if_true]

theorem ground_ne {F : Type} [Flt F] (E : Ext F) (f : List Int) (c : Int) (K : Unit) (hc : ¬ c = 0) :
    Old.dup_mul_ground E f c K = f.map fun x => x * c := by
  cases f with
  | nil => simp [Old.dup_mul_ground]
  | cons x xs =>
    have h1 : (len (x :: xs) = 0) = False := by rw [len_cons]; exact lenne xs
    simp only [Old.dup_mul_ground, h1, hc, not_false_eq_true, not_true_eq_false, or_self, if_false]

theorem term_ne {F : Type} [Flt F] (E : Ext F) (y : Int) (ys : List Int) (c i : Int) (K : Unit) (hc : ¬ c = 0) :
    Old.dup_mul_term E (y :: ys) c i K = ((y :: ys).map fun x => x * c) ++ List.replicate (Int.toNat i) 0 := by
  have h1 : (len (y :: ys) = 0) = False := by rw [len_cons]; exact lenne ys
  simp only [Old.dup_mul_term, h1, hc, not_false_eq_true, not_true_eq_false, or_self, if_false]

theorem LC_cons {F : Type} [Flt F] (E : Ext F) (x : Int) (xs : List Int) (K : Unit) : Old.dup_LC E (x :: xs) K = .ok x := by
  have h1 : (len (x :: xs) = 0) = False := by rw [len_cons]; exact lenne xs
  unfold Old.dup_LC
  simp only [h1, get0, pure_eq_ok, ok_bind, not_false_eq_true, not_true_eq_false, if_false]

abbrev St := Int × List Int × Int

def OB {F : Type} [Flt F] (E : Ext F) (g : List Int) (lc : Int) (K : Unit) : St → Res (Step St (List Int)) := fun s =>
  Old.dup_LC E s.2.1 K >>= fun lr =>
    Old.dup_sub E (Old.dup_mul_ground E s.2.1 lc K) (Old.dup_mul_term E g lr (s.2.2 - (len g - 1)) K) K >>= fun r =>
      if len r - 1 < len g - 1 then .ok (.stop (s.1 - 1, r, len r - 1))
      else if ¬ (len r - 1 < s.2.2) then
        ((.error (.other "PolynomialDivisionFailed") : Res (List Int)) >>= fun u => .ok (.ret u))
      else .ok (.next (s.1 - 1, r, len r - 1))

theorem OB_ok {F : Type} [Flt F] (E : Ext F) (lc c N : Int) (t W : List Int) (n : Nat) (K : Unit) (hl : ¬ lc = 0) (hc : ¬ c = 0)
    (h : W.length = t.length + n) :
    OB E (lc :: t) lc K (N, c :: W, len (c :: W) - 1) =
      if len (strip (stepW lc c t W)) - 1 < len (lc :: t) - 1 then
        .ok (.stop (N - 1, strip (stepW lc c t W), len (strip (stepW lc c t W)) - 1))
      else .ok (.next (N - 1, strip (stepW lc c t W), len (strip (stepW lc c t W)) - 1)) := by
  unfold OB
  have hi : Int.toNat (len (c :: W) - 1 - (len (lc :: t) - 1)) = n := by simp only [len, List.length_cons]; omega
  simp only [LC_cons, ok_bind, ground_ne E _ _ K hl, term_ne E _ _ _ _ K hc, hi]
  have e : Old.dup_sub E ((c :: W).map fun x => x * lc) (((lc :: t).map fun x => x * c) ++ List.replicate n 0) K =
      .ok (strip (stepW lc c t W)) := by
    simp only [List.map_cons, List.cons_append]
    rw [sub_same E _ _ _ _ K (by simp; omega)]
    simp only [List.zip_cons_cons, List.map_cons]
    rw [zip_step lc c n t W h]
    have h0 : c * lc - lc * c = 0 := by rw [Int.mul_comm]; omega
    rw [h0]
    simp [strip]
  rw [e, ok_bind]
  have s1 := strip_len (stepW lc c t W)
  have s2 := stepW_len lc c t W (by omega)
  have h2 : (len (strip (stepW lc c t W)) - 1 < len (c :: W) - 1) = True := eq_true (by simp only [len, List.length_cons]; omega)
  simp only [h2, not_true_eq_false, if_false]

theorem old_loop {F : Type} [Flt F] (E : Ext F) (lc : Int) (t : List Int) (K : Unit) (hl : ¬ lc = 0) (n : Nat) :
    ∀ (W : List Int) (N : Int), W.length = t.length + n →
      (if len (strip W) - 1 < len (lc :: t) - 1 then (.ok (.inl (N, strip W, len (strip W) - 1)) : Res (St ⊕ List Int))
        else whileStep (OB E (lc :: t) lc K) (N, strip W, len (strip W) - 1)) =
      .ok (.inl (N - ((S lc t n W).2 : Int), strip (S lc t n W).1, len (strip (S lc t n W).1) - 1)) := by
  induction n with
  | zero =>
    intro W N h
    have s1 := strip_len W
    rw [if_pos (by simp only [len, List.length_cons]; omega)]
    simp [S]
  | succ n ih =>
    intro W N h
    cases W with
    | nil => simp at h
    | cons c W =>
      have h' : W.length = t.length + n := by simp at h; omega
      by_cases hc : c = 0
      · have e1 : strip (c :: W) = strip W := by simp [strip, hc]
        have e2 : S lc t (n + 1) (c :: W) = S lc t n W := by simp [S, hc]
        rw [e1, e2]
        exact ih W N h'
      · have e1 : strip (c :: W) = c :: W := by simp [strip, hc]
        have e2 : S lc t (n + 1) (c :: W) = ((S lc t n (stepW lc c t W)).1, (S lc t n (stepW lc c t W)).2 + 1) := by simp [S, hc]
        rw [e1, e2, if_neg (by simp only [len, List.length_cons]; omega), whileStep_unfold, OB_ok E lc c N t W n K hl hc h']
        have := ih (stepW lc c t W) (N - 1) (by rw [stepW_len lc c t W (by omega)]; exact h')
        have e3 : N - (((S lc t n (stepW lc c t W)).2 + 1 : Nat) : Int) = N - 1 - ((S lc t n (stepW lc c t W)).2 : Int) := by omega
        simp only [e3]
        rw [← this]
        by_cases hx : len (strip (stepW lc c t W)) - 1 < len (lc :: t) - 1
        · rw [if_pos hx, if_pos hx]
        · rw [if_neg hx, if_neg hx]

/-! the rewrite, general case -/

def NB (f g : List Int) (lc : Int) (s : List Int × Int × Int) (i : Int) : Res (List Int × Int × Int) :=
  pyGet s.1 0 >>= fun c =>
    (if ¬ (c = 0) then
      List.mapM (m := Res) (fun j => pyGet s.1 j >>= fun x => pyGet g j >>= fun y => .ok (lc * x - c * y)) (pyRange 1 (len g - 1 + 1)) >>=
        fun r => .ok (r, s.2.1 * lc, s.2.2 - 1)
    else .ok (pySlice s.1 (some 1) none, s.2.1, s.2.2)) >>= fun (q : List Int × Int × Int) =>
      (if i < len g - 1 + (len f - (len g - 1)) then pyGet f i >>= fun y => .ok (q.1 ++ [q.2.1 * y]) else .ok q.1) >>= fun r =>
        .ok (r, q.2.1, q.2.2)

theorem NB_pass (f t : List Int) (lc c b m i : Int) (w : List Int) (hw : w.length = t.length) :
    ∃ (z : List Int) (b1 : Int) (d : Nat), z.length = t.length ∧
      NB f (lc :: t) lc (c :: w, b, m) i =
        ((if i < len f then pyGet f i >>= fun y => .ok (z ++ [b1 * y]) else .ok z) >>= fun r => .ok (r, b1, m - (d : Int))) ∧
      ∀ (R : List Int) (q : Nat), S lc t (q + 1) (c :: w ++ R.map fun x => b * x) =
        ((S lc t q (z ++ R.map fun x => b1 * x)).1, (S lc t q (z ++ R.map fun x => b1 * x)).2 + d) := by
  have hD : len (lc :: t) - 1 + (len f - (len (lc :: t) - 1)) = len f := by omega
  by_cases hc : c = 0
  · refine ⟨w, b, 0, hw, ?_, ?_⟩
    · unfold NB
      have hs : pySlice (c :: w) (some 1) none = w := by
        rw [slice_from _ _ (by omega) (by simp only [len, List.length_cons]; omega)]; rfl
      have hc' := eq_true hc
      simp only [get0, ok_bind, hc', hD, hs, not_true_eq_false, if_false, Int.ofNat_zero, Int.sub_zero, Int.natCast_zero]
    · intro R q
      rw [List.cons_append, S, if_pos hc]
      rfl
  · refine ⟨(List.zip w t).map fun p => lc * p.1 - c * p.2, b * lc, 1, by simp; omega, ?_, ?_⟩
    · unfold NB
      have hc' := eq_false hc
      simp only [get0, ok_bind, hc', hD, not_false_eq_true, if_true, mapM_tail lc c w t hw]
      rfl
    · intro R q
      rw [List.cons_append, S, if_neg hc, stepW_append lc c t w _ hw, List.map_map]
      have : ((fun x => lc * x) ∘ fun x => b * x) = fun x => b * lc * x := by
        funext x
        show lc * (b * x) = b * lc * x
        rw [← Int.mul_assoc, Int.mul_comm lc b]
      rw [this]

theorem new_loop (f t : List Int) (lc : Int) (U : Int) (hU : U = len f + 1) : ∀ (R : List Int) (i : Nat) (w : List Int) (b m : Int),
    w.length = t.length + 1 → i + R.length = f.length → f.drop i = R →
    ∃ b', List.foldlM (m := Res) (NB f (lc :: t) lc) (w, b, m) (pyRange i U) =
      .ok ((S lc t (R.length + 1) (w ++ R.map fun x => b * x)).1, b', m - ((S lc t (R.length + 1) (w ++ R.map fun x => b * x)).2 : Int)) := by
  intro R
  induction R with
  | nil =>
    intro i w b m hw hi hd
    cases w with
    | nil => simp at hw
    | cons c w =>
      obtain ⟨z, b1, d, hz, h1, h2⟩ := NB_pass f t lc c b m i w (by simpa using hw)
      have h3 := h2 [] 0
      simp at hi
      refine ⟨b1, ?_⟩
      rw [range_cons _ _ (by unfold len at hU; omega), foldlM_cons, h1, if_neg (by unfold len; omega), ok_bind, ok_bind,
        range_nil _ _ (by unfold len at hU; omega), foldlM_nil]
      simp only [List.length_nil, h3, S]
      simp
  | cons x R ih =>
    intro i w b m hw hi hd
    cases w with
    | nil => simp at hw
    | cons c w =>
      obtain ⟨z, b1, d, hz, h1, h2⟩ := NB_pass f t lc c b m i w (by simpa using hw)
      have h3 := h2 (x :: R) (R.length + 1)
      simp only [List.length_cons] at hi
      have hif : i < f.length := by omega
      have hx := List.drop_eq_getElem_cons hif
      rw [hd] at hx
      injection hx with hx1 hx2
      obtain ⟨b', h4⟩ := ih (i + 1) (z ++ [b1 * x]) b1 (m - d) (by simp [hz]) (by omega) hx2.symm
      refine ⟨b', ?_⟩
      have ei : ((i + 1 : Nat) : Int) = (i : Int) + 1 := by omega
      rw [ei] at h4
      rw [range_cons _ _ (by unfold len at hU; omega), foldlM_cons, h1, if_pos (by unfold len; omega), pyGet_lt f i hif, ← hx1,
        ok_bind, ok_bind, ok_bind, h4]
      have e5 : z ++ [b1 * x] ++ R.map (fun x => b1 * x) = z ++ (x :: R).map (fun x => b1 * x) := by simp
      rw [e5]
      simp only [List.length_cons, h3]
      congr 3
      omega

/-! the rewrite, two steps at once -/

def rr (lc c C : Int) : Int → List Int → List Int → List Int
  | _, _, [] => []
  | p, [], x :: _ => [lc * lc * x - C * p]
  | p, b :: t, x :: F => (lc * lc * x - c * lc * b - C * p) :: rr lc c C b t F

theorem rr_zero (lc c : Int) (t : List Int) : ∀ (p : Int) (F : List Int), F.length = t.length + 1 →
    rr lc c 0 p t F = (stepW lc c t F).map fun x => x * lc := by
  induction t with
  | nil =>
    intro p F h
    match F, h with
    | [x], _ =>
      simp only [rr, stepW, List.map_cons, List.map_nil]
      congr 1
      rw [Int.zero_mul, Int.sub_zero, Int.mul_assoc, Int.mul_comm]
  | cons b t ih =>
    intro p F h
    cases F with
    | nil => simp at h
    | cons x F =>
      simp only [rr, stepW, List.map_cons, ih b F (by simpa using h)]
      congr 1
      rw [Int.zero_mul, Int.sub_zero, Int.sub_mul]
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem rr_two (lc c C : Int) (t : List Int) : ∀ (p : Int) (F : List Int), F.length = t.length + 1 →
    rr lc c C p t F = stepW lc C (p :: t) (stepW lc c t F) := by
  induction t with
  | nil =>
    intro p F h
    match F, h with
    | [x], _ =>
      simp only [rr, stepW, List.map_cons, List.map_nil]
      rw [Int.mul_assoc]
  | cons b t ih =>
    intro p F h
    cases F with
    | nil => simp at h
    | cons x F =>
      simp only [rr]
      rw [ih b F (by simpa using h)]
      simp only [stepW]
      congr 1
      rw [Int.mul_sub]
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem two (lc c C : Int) (t : List Int) : ∀ (A B F : List Int) (p : Int), F.length = t.length + 1 → A.length = B.length + 1 →
    ∃ l y q, List.mapM (m := Res) (fun j => pyGet (A ++ F) j >>= fun x => pyGet (B ++ p :: t) j >>= fun b =>
        pyGet (B ++ p :: t) (j - 1) >>= fun a => .ok (lc * lc * x - c * lc * b - C * a)) (pyRange (len A) (len A + len t)) = .ok l ∧
      pyGet (A ++ F) (-1) = .ok y ∧ pyGet (B ++ p :: t) (-1) = .ok q ∧ l ++ [lc * lc * y - C * q] = rr lc c C p t F := by
  induction t with
  | nil =>
    intro A B F p h hA
    match F, h with
    | [x], _ =>
      refine ⟨[], x, p, ?_, pyGet_last_append A x, pyGet_last_append B p, rfl⟩
      rw [range_nil _ _ (by simp)]
      rfl
  | cons b t ih =>
    intro A B F p h hA
    cases F with
    | nil => simp at h
    | cons x F =>
      obtain ⟨l, y, q, h1, h2, h3, h4⟩ := ih (A ++ [x]) (B ++ [p]) F b (by simpa using h) (by simp [hA])
      have eA : A ++ [x] ++ F = A ++ x :: F := by simp
      have eB : B ++ [p] ++ b :: t = B ++ p :: b :: t := by simp
      rw [eA] at h1 h2
      rw [eB] at h1 h3
      refine ⟨(lc * lc * x - c * lc * b - C * p) :: l, y, q, ?_, h2, h3, ?_⟩
      · have pt := len_nonneg t
        rw [range_cons _ _ (by rw [len_cons]; omega), mapM_cons']
        have g1 := pyGet_mid A x F
        have g2 := pyGet_mid B p (b :: t)
        have g3 := pyGet_mid (B ++ [p]) b t
        rw [eB] at g3
        have l1 : len (B ++ [p]) = len A := by simp only [len, hA, List.length_append, List.length_cons, List.length_nil] <;> omega
        have l2 : len A - 1 = len B := by simp only [len, hA] <;> omega
        have l3 : len (A ++ [x]) = len A + 1 := by simp
        have l4 : len A + len (b :: t) = len A + 1 + len t := by rw [len_cons]; omega
        rw [l1] at g3
        rw [l3] at h1
        rw [l4, h1, l2, g1, g2, g3]
        rfl
      · simp only [rr, List.cons_append, h4]

theorem pow_ne (a : Int) (h : ¬ a = 0) (n : Nat) : ¬ a ^ n = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Int.pow_succ]; exact Int.mul_ne_zero ih h

theorem pow_nat (a : Int) (n : Nat) : pyPow a (n : Int) = .ok (a ^ n) := by
  have h : ¬ (n : Int) < 0 := by omega
  simp [pyPow, h]

/-- What both versions give when neither leading coefficient is zero, before the leading zeros go. -/
def V (lc : Int) (t : List Int) (n : Nat) (f : List Int) : List Int :=
  (S lc t n f).1.map fun x => x * lc ^ (n - (S lc t n f).2)

theorem old_nz {F : Type} [Flt F] (E : Ext F) (lc c : Int) (t W : List Int) (k : Nat) (K : Unit) (hl : ¬ lc = 0) (hc : ¬ c = 0)
    (h : W.length = t.length + k) :
    (whileStep (OB E (lc :: t) lc K) (len (c :: W) - 1 - (len (lc :: t) - 1) + 1, c :: W, len (c :: W) - 1) >>= fun st =>
      match st with
      | .inl s => pyPow lc s.1 >>= fun u => .ok (Old.dup_mul_ground E s.2.1 u K)
      | .inr r => .ok r) = .ok (strip (V lc t (k + 1) (c :: W))) := by
  have e1 : strip (c :: W) = c :: W := by simp [strip, hc]
  have hN : len (c :: W) - 1 - (len (lc :: t) - 1) + 1 = ((k + 1 : Nat) : Int) := by simp only [len, List.length_cons]; omega
  have hr := old_loop E lc t K hl (k + 1) (c :: W) ((k + 1 : Nat) : Int) (by simp; omega)
  rw [e1, if_neg (by simp only [len, List.length_cons]; omega)] at hr
  have hle := S_le lc t (k + 1) (c :: W)
  have hM : ((k + 1 : Nat) : Int) - ((S lc t (k + 1) (c :: W)).2 : Int) = ((k + 1 - (S lc t (k + 1) (c :: W)).2 : Nat) : Int) := by omega
  rw [hN, hr, ok_bind]
  simp only [hM, pow_nat, ok_bind, ground_ne E _ _ K (pow_ne lc hl _)]
  unfold V
  rw [strip_map _ (pow_ne lc hl _)]

theorem new_gen (lc c : Int) (t W : List Int) (k : Nat) (h : W.length = t.length + k) :
    (List.foldlM (m := Res) (NB (c :: W) (lc :: t) lc)
        (pySlice (c :: W) none (some (len (lc :: t) - 1 + 1)), 1, len (c :: W) - (len (lc :: t) - 1))
        (pyRange (len (lc :: t) - 1 + 1) (len (lc :: t) - 1 + (len (c :: W) - (len (lc :: t) - 1)) + 1)) >>= fun s =>
      (if ¬ (s.2.2 = 0) ∧ ¬ (lc = 1) then pyPow lc s.2.2 >>= fun u => .ok (u, s.1.map fun a => a * u) else .ok (s.2.1, s.1)) >>= fun q =>
        .ok q.2) = .ok (V lc t (k + 1) (c :: W)) := by
  have hlo : len (lc :: t) - 1 + 1 = ((t.length + 1 : Nat) : Int) := by simp only [len, List.length_cons]; omega
  have hm : len (c :: W) - (len (lc :: t) - 1) = ((k + 1 : Nat) : Int) := by simp only [len, List.length_cons]; omega
  have hhi : len (lc :: t) - 1 + (len (c :: W) - (len (lc :: t) - 1)) + 1 = len (c :: W) + 1 := by omega
  have hR : ((c :: W).drop (t.length + 1)).length = k := by simp; omega
  obtain ⟨b', hr⟩ := new_loop (c :: W) t lc (len (c :: W) + 1) rfl ((c :: W).drop (t.length + 1)) (t.length + 1)
    ((c :: W).take (t.length + 1)) 1 ((k + 1 : Nat) : Int) (by simp; omega) (by simp; omega) rfl
  have hone : (fun x : Int => 1 * x) = id := by funext x; exact Int.one_mul x
  rw [hone, List.map_id, List.take_append_drop, hR] at hr
  have hle := S_le lc t (k + 1) (c :: W)
  have hM : ((k + 1 : Nat) : Int) - ((S lc t (k + 1) (c :: W)).2 : Int) = ((k + 1 - (S lc t (k + 1) (c :: W)).2 : Nat) : Int) := by omega
  have hs : pySlice (c :: W) none (some ((t.length + 1 : Nat) : Int)) = (c :: W).take (t.length + 1) := by
    rw [slice_to _ _ (by omega) (by simp only [len, List.length_cons]; omega)]; rfl
  rw [hhi, hm, hlo, hs, hr, ok_bind, hM]
  unfold V
  generalize k + 1 - (S lc t (k + 1) (c :: W)).2 = M
  generalize (S lc t (k + 1) (c :: W)).1 = X
  have hid : lc ^ M = 1 → X = X.map fun x => x * lc ^ M := by
    intro h1
    rw [h1]
    have : (fun x : Int => x * 1) = id := by funext x; exact Int.mul_one x
    rw [this, List.map_id]
  by_cases h1 : lc = 1
  · have hp : lc ^ M = 1 := by rw [h1]; exact Int.one_pow
    rw [if_neg (fun h => h.2 h1), ok_bind]
    exact congrArg Except.ok (hid hp)
  · by_cases h0 : M = 0
    · have hp : lc ^ M = 1 := by rw [h0]; exact Int.pow_zero lc
      rw [if_neg (fun h => h.1 (by show ((M : Nat) : Int) = 0; omega)), ok_bind]
      exact congrArg Except.ok (hid hp)
    · rw [if_pos ⟨by show ¬ ((M : Nat) : Int) = 0; omega, h1⟩]
      show ((pyPow lc (M : Int) >>= _) >>= _) = _
      rw [pow_nat]
      rfl

theorem new_two (lc c : Int) (t W : List Int) (hc : ¬ c = 0) (h : W.length = t.length + 1) :
    ((if ¬ (len (lc :: t) - 1 = 0) then pyGet (c :: W) 1 >>= fun x => pyGet (lc :: t) 1 >>= fun y => .ok (lc * x - c * y) else .ok 0) >>=
      fun C => List.mapM (m := Res) (fun j => pyGet (c :: W) j >>= fun x => pyGet (lc :: t) j >>= fun b =>
        pyGet (lc :: t) (j - 1) >>= fun a => .ok (lc * lc * x - c * lc * b - C * a)) (pyRange 2 (len (lc :: t) - 1 + 1)) >>= fun r =>
      if ¬ (len (lc :: t) - 1 = 0) then pyGet (c :: W) (-1) >>= fun y => pyGet (lc :: t) (-1) >>= fun q =>
        .ok (r ++ [lc * lc * y - C * q]) else .ok r) = .ok (V lc t (1 + 1) (c :: W)) := by
  cases W with
  | nil => simp at h
  | cons f1 F =>
    cases t with
    | nil =>
      have hF : F = [] := by
        cases F with
        | nil => rfl
        | cons x F => simp at h
      subst hF
      have h0 : (len [lc] - 1 = 0) = True := eq_true (by simp [len])
      have hr : pyRange 2 (len [lc] - 1 + 1) = [] := range_nil _ _ (by simp [len])
      have hX : (S lc [] (1 + 1) [c, f1]).1 = [] := by
        rw [S, if_neg hc]
        simp only [stepW, List.map_cons, List.map_nil]
        rw [S]
        split <;> simp [S, stepW]
      unfold V
      rw [hX, hr]
      simp only [h0, not_true_eq_false, if_false, ok_bind, mapM_nil', List.map_nil]
    | cons g1 t =>
      have hF : F.length = t.length + 1 := by simpa using h
      have pt := len_nonneg t
      have h0 : (len (lc :: g1 :: t) - 1 = 0) = False := eq_false (by rw [len_cons, len_cons]; omega)
      have hhi : len (lc :: g1 :: t) - 1 + 1 = 2 + len t := by rw [len_cons, len_cons]; omega
      have a1 : pyGet (c :: f1 :: F) 1 = .ok f1 := get_succ c (f1 :: F) 0 f1 (by omega) (get0 f1 F)
      have a2 : pyGet (lc :: g1 :: t) 1 = .ok g1 := get_succ lc (g1 :: t) 0 g1 (by omega) (get0 g1 t)
      obtain ⟨l, y, q, h1, h2, h3, h4⟩ := two lc c (lc * f1 - c * g1) t [c, f1] [lc] F g1 hF rfl
      have hA : len [c, f1] = 2 := rfl
      rw [hA] at h1
      simp only [List.cons_append, List.nil_append] at h1 h2 h3
      simp only [h0, not_false_eq_true, if_true, a1, a2, ok_bind, hhi]
      rw [h1, ok_bind, h2, ok_bind, h3, ok_bind, h4]
      congr 1
      unfold V
      have hS : S lc (g1 :: t) (1 + 1) (c :: f1 :: F) =
          ((S lc (g1 :: t) 1 ((lc * f1 - c * g1) :: stepW lc c t F)).1, (S lc (g1 :: t) 1 ((lc * f1 - c * g1) :: stepW lc c t F)).2 + 1) := by
        rw [S, if_neg hc]
        rfl
      rw [hS]
      by_cases hC : lc * f1 - c * g1 = 0
      · have hS1 : S lc (g1 :: t) 1 ((lc * f1 - c * g1) :: stepW lc c t F) = (stepW lc c t F, 0) := by rw [S, if_pos hC]; rfl
        rw [hS1, hC, rr_zero lc c t g1 F hF]
        have hp : lc ^ (1 + 1 - (0 + 1)) = lc := by
          show lc ^ 1 = lc
          rw [Int.pow_succ, Int.pow_zero, Int.one_mul]
        simp only [hp]
      · have hS1 : S lc (g1 :: t) 1 ((lc * f1 - c * g1) :: stepW lc c t F) =
            (stepW lc (lc * f1 - c * g1) (g1 :: t) (stepW lc c t F), 0 + 1) := by rw [S, if_neg hC]; rfl
        rw [hS1, rr_two lc c _ t g1 F hF]
        have hp : lc ^ (1 + 1 - (0 + 1 + 1)) = 1 := Int.pow_zero lc
        have : (fun x : Int => x * 1) = id := by funext x; exact Int.mul_one x
        simp only [hp, this, List.map_id]

/-! leading coefficients that are zero -/

theorem OB_zero {F : Type} [Flt F] (E : Ext F) (t W : List Int) (N : Int) (K : Unit) :
    OB E (0 :: t) 0 K (N, 0 :: W, len (0 :: W) - 1) = .ok (.stop (N - 1, [], -1)) := by
  have pt := len_nonneg t
  have e : Old.dup_sub E (Old.dup_mul_ground E (0 :: W) 0 K) (Old.dup_mul_term E (0 :: t) 0 (len (0 :: W) - 1 - (len (0 :: t) - 1)) K) K = .ok [] := by
    simp [Old.dup_mul_ground, Old.dup_mul_term, Old.dup_sub, Old.dup_neg]
  unfold OB
  simp only [LC_cons, ok_bind, e]
  rw [if_pos (by rw [len_cons, len_nil]; omega)]
  rfl

theorem OB_raise {F : Type} [Flt F] (E : Ext F) (lc c : Int) (t W : List Int) (k : Nat) (N : Int) (K : Unit)
    (h : W.length = t.length + k) (hx : (lc = 0 ∧ ¬ c = 0) ∨ (¬ lc = 0 ∧ c = 0)) :
    OB E (lc :: t) lc K (N, c :: W, len (c :: W) - 1) = .error (.other "PolynomialDivisionFailed") := by
  have hi : Int.toNat (len (c :: W) - 1 - (len (lc :: t) - 1)) = k := by simp only [len, List.length_cons]; omega
  have e : ∃ r, Old.dup_sub E (Old.dup_mul_ground E (c :: W) lc K)
      (Old.dup_mul_term E (lc :: t) c (len (c :: W) - 1 - (len (lc :: t) - 1)) K) K = .ok r ∧ r.length = W.length + 1 := by
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [term_ne E _ _ _ _ K h2, hi]
      refine ⟨Old.dup_neg E (((lc :: t).map fun x => x * c) ++ List.replicate k 0) K, ?_, ?_⟩
      · simp [Old.dup_mul_ground, Old.dup_sub, h1]
      · simp [Old.dup_neg]; omega
    · rw [ground_ne E _ _ K h1]
      refine ⟨(c :: W).map fun x => x * lc, ?_, by simp⟩
      have hl : (len ((c :: W).map fun x => x * lc) = 0) = False := by rw [len_map, len_cons]; exact lenne W
      have hz : Old.dup_mul_term E (lc :: t) c (len (c :: W) - 1 - (len (lc :: t) - 1)) K = [] := by
        simp [Old.dup_mul_term, h2]
      rw [hz]
      unfold Old.dup_sub
      simp only [hl, len_nil, not_true_eq_false, not_false_eq_true, if_false, if_true, pure_eq_ok]
  obtain ⟨r, hr, hlen⟩ := e
  unfold OB
  simp only [LC_cons, ok_bind, hr]
  rw [if_neg (by simp only [len, List.length_cons]; omega), if_pos (by simp only [len, List.length_cons]; omega)]
  rfl

theorem main : Prog.Statement := by
  intro F _ E f g K _
  unfold New.dup_prem Old.dup_prem New._dup_prem_ints Old.dup_degree_for0
  simp only [pure_eq_ok, bind_ok_right, strip_ok]
  cases g with
  | nil => simp
  | cons lc t =>
    have pt := len_nonneg t
    have hg : (len (lc :: t) = 0) = False := by rw [len_cons]; exact lenne t
    by_cases hd : len f ≤ len (lc :: t) - 1
    · have h1 := eq_true hd
      have h2 : (len f - 1 < len (lc :: t) - 1) = True := eq_true (by omega)
      simp only [hg, h1, h2, not_true_eq_false, not_false_eq_true, if_false, if_true]
    · have h1 := eq_false hd
      have h2 : (len f - 1 < len (lc :: t) - 1) = False := eq_false (by omega)
      cases f with
      | nil => exact absurd (by rw [len_cons, len_nil]; omega) hd
      | cons c W =>
        have hk0 : t.length ≤ W.length := by simp only [len, List.length_cons] at hd; omega
        obtain ⟨k, hk⟩ := Nat.le.dest hk0
        have hk := hk.symm
        simp only [hg, h1, h2, LC_cons, get0, ok_bind, not_true_eq_false, not_false_eq_true, if_false]
        by_cases hl : lc = 0
        · have hl' := eq_true hl
          by_cases hc : c = 0
          · subst hl
            subst hc
            change _ = (whileStep (OB E (0 :: t) 0 K) (len (0 :: W) - 1 - (len (0 :: t) - 1) + 1, 0 :: W, len (0 :: W) - 1) >>= _)
            rw [whileStep_unfold, OB_zero]
            have hN : len (0 :: W) - 1 - (len (0 :: t) - 1) + 1 - 1 = (k : Int) := by simp only [len, List.length_cons]; omega
            rw [hN]
            show _ = (pyPow 0 (k : Int) >>= fun u => Except.ok (Old.dup_mul_ground E [] u K))
            rw [pow_nat]
            simp [Old.dup_mul_ground]
          · have hc' := eq_false hc
            change _ = (whileStep (OB E (lc :: t) lc K) (len (c :: W) - 1 - (len (lc :: t) - 1) + 1, c :: W, len (c :: W) - 1) >>= _)
            rw [whileStep_unfold, OB_raise E lc c t W k _ K hk (.inl ⟨hl, hc⟩)]
            simp only [hl', hc', not_true_eq_false, not_false_eq_true, if_false, if_true, decide_true, ok_bind]
            rfl
        · have hl' := eq_false hl
          by_cases hc : c = 0
          · have hc' := eq_true hc
            change _ = (whileStep (OB E (lc :: t) lc K) (len (c :: W) - 1 - (len (lc :: t) - 1) + 1, c :: W, len (c :: W) - 1) >>= _)
            rw [whileStep_unfold, OB_raise E lc c t W k _ K hk (.inr ⟨hl, hc⟩)]
            simp only [hl', hc', not_true_eq_false, not_false_eq_true, if_false, if_true, decide_true, ok_bind]
            rfl
          · have hc' := eq_false hc
            refine Eq.trans ?_ (old_nz E lc c t W k K hl hc hk).symm
            simp only [hl', hc', not_true_eq_false, not_false_eq_true, if_false, if_true, decide_false, Bool.false_eq_true, ok_bind]
            by_cases hn : len (c :: W) - (len (lc :: t) - 1) = 2
            · have hn' := eq_true hn
              have hk1 : k = 1 := by simp only [len, List.length_cons] at hn; omega
              subst hk1
              simp only [hn', if_true]
              exact congrArg (fun q : Res (List Int) => q >>= fun r => Except.ok (strip r)) (new_two lc c t W hc hk)
            · have hn' := eq_false hn
              simp only [hn', if_false]
              exact congrArg (fun q : Res (List Int) => q >>= fun r => Except.ok (strip r)) (new_gen lc c t W k hk)
