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

theorem max_ok (xs : List Int) (h : xs ≠ []) : ∃ n, pyMaxInts xs = .ok n := by
  cases xs with
  | nil => exact absurd rfl h
  | cons x xs => exact ⟨_, rfl⟩

theorem min_ok (xs : List Int) (h : xs ≠ []) : ∃ n, pyMinInts xs = .ok n := by
  cases xs with
  | nil => exact absurd rfl h
  | cons x xs => exact ⟨_, rfl⟩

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

theorem fold_min_le (xs : List Int) : ∀ s : Int, xs.foldl min s ≤ s ∧ ∀ x ∈ xs, xs.foldl min s ≤ x := by
  induction xs with
  | nil => intro s; simp
  | cons y ys ih =>
    intro s
    have h := ih (min s y)
    refine ⟨by simp only [List.foldl_cons]; omega, ?_⟩
    intro x hx
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact h.2 x hx

theorem min_le' (xs : List Int) (n : Int) (h : pyMinInts xs = .ok n) : ∀ x ∈ xs, n ≤ x := by
  cases xs with
  | nil => simp
  | cons y ys =>
    simp only [pyMinInts, Except.ok.injEq] at h
    subst h
    have h := fold_min_le ys y
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact h.2 x hx

/-- The items of a list as a sequence, 0 after the end. -/
def gd (f : List Int) (k : Nat) : Int := f.getD k 0

theorem gd_nil (k : Nat) : gd [] k = 0 := by simp [gd]
theorem gd_zero (c : Int) (f : List Int) : gd (c :: f) 0 = c := by simp [gd]
theorem gd_succ (c : Int) (f : List Int) (k : Nat) : gd (c :: f) (k + 1) = gd f k := by simp [gd]
theorem gd_out (f : List Int) (k : Nat) (h : f.length ≤ k) : gd f k = 0 := by simp [gd, List.getD, List.getElem?_eq_none h]
theorem gd_in (f : List Int) (k : Nat) (h : k < f.length) : gd f k = f[k] := by simp [gd, List.getD, List.getElem?_eq_getElem h]

theorem get_gd (f : List Int) (i : Int) (h : 0 ≤ i) (h2 : i.toNat < f.length) : pyGet f i = .ok (gd f i.toNat) := by
  rw [get_in f i h h2, gd_in f _ h2]

theorem gd_bound (f : List Int) (M : Int) (hM : 0 ≤ M) (h : ∀ x ∈ f, 0 ≤ x ∧ x ≤ M) (k : Nat) : 0 ≤ gd f k ∧ gd f k ≤ M := by
  by_cases hk : k < f.length
  · rw [gd_in f k hk]; exact h _ (List.getElem_mem hk)
  · rw [gd_out f k (by omega)]; omega

/-- Sum of the first terms of a sequence. -/
def SS (H : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => SS H n + H n

theorem SS_congr (H G : Nat → Int) (n : Nat) (h : ∀ k, k < n → H k = G k) : SS H n = SS G n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [SS]; rw [ih (fun k hk => h k (by omega)), h n (by omega)]

theorem SS_zero (H : Nat → Int) (n : Nat) (h : ∀ k, k < n → H k = 0) : SS H n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [SS]; rw [ih (fun k hk => h k (by omega)), h n (by omega)]; rfl

theorem SS_tail (H : Nat → Int) (a d : Nat) (h : ∀ k, a ≤ k → k < a + d → H k = 0) : SS H (a + d) = SS H a := by
  induction d with
  | zero => rfl
  | succ d ih =>
    show SS H (a + d) + H (a + d) = SS H a
    rw [ih (fun k h1 h2 => h k h1 (by omega)), h (a + d) (by omega) (by omega)]; omega

theorem SS_shift (H : Nat → Int) (n : Nat) : SS H (n + 1) = H 0 + SS (fun k => H (k + 1)) n := by
  induction n with
  | zero => simp [SS]
  | succ n ih =>
    show SS H (n + 1) + H (n + 1) = H 0 + (SS (fun k => H (k + 1)) n + H (n + 1))
    rw [ih]; omega

theorem mem_range (lo hi j : Int) (h : j ∈ pyRange lo hi) : lo ≤ j ∧ j < hi := by
  simp only [pyRange, List.mem_map, List.mem_range] at h
  obtain ⟨k, hk, rfl⟩ := h
  omega

theorem fold_SS (H : Nat → Int) (h : Int → Int) (lo hi s : Int) (h0 : 0 ≤ lo) (h1 : lo ≤ hi) (e : ∀ k : Nat, h (k : Int) = H k) :
    (pyRange lo hi).foldl (fun s j => s + h j) s = s + SS H hi.toNat - SS H lo.toNat := by
  have key : ∀ n : Nat, (List.range n).foldl (fun s (k : Nat) => s + h (lo + (k : Int))) s = s + SS H (lo.toNat + n) - SS H lo.toNat := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, ih]
      have : lo + (n : Int) = ((lo.toNat + n : Nat) : Int) := by omega
      simp only [List.foldl_cons, List.foldl_nil]
      rw [this, e]
      show _ = s + (SS H (lo.toNat + n) + H (lo.toNat + n)) - SS H lo.toNat
      omega
  rw [pyRange, List.foldl_map, key]
  have : lo.toNat + (hi - lo).toNat = hi.toNat := by omega
  rw [this]

/-- A loop over `range(0, N)` whose state after `k` passes is `st k`. -/
theorem range_inv {σ : Type} (body : σ → Int → Res σ) (st : Nat → σ) (N : Nat) (h : ∀ k, k < N → body (st k) (k : Int) = .ok (st (k + 1))) :
    List.foldlM (m := Res) body (st 0) (pyRange 0 (N : Int)) = .ok (st N) := by
  have key : ∀ n : Nat, n ≤ N → List.foldlM (m := Res) body (st 0) ((List.range n).map (fun k : Nat => (0 : Int) + (k : Int))) = .ok (st n) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.map_append, List.foldlM_append, ih (by omega)]
      rw [ok_bind, List.map_cons, List.map_nil, foldlM_cons, Int.zero_add, h n (by omega)]
      rfl
  have := key N (Nat.le_refl N)
  simpa [pyRange] using this

theorem range_err {σ : Type} (body : σ → Int → Res σ) (s : σ) (e : Err) (N : Int) (hN : 0 < N) (h : body s 0 = .error e) :
    List.foldlM (m := Res) body s (pyRange 0 N) = .error e := by
  obtain ⟨M, hM⟩ : ∃ M, (N - 0).toNat = M + 1 := ⟨(N - 1).toNat, by omega⟩
  rw [pyRange, hM, List.range_succ_eq_map, List.map_cons, foldlM_cons]
  simp only [Int.zero_add]
  show (body s 0 >>= _) = _
  rw [h]; rfl

theorem set_map {α : Type} (N : Nat) (c : Nat → α) (k : Nat) (v : α) :
    ((List.range N).map c).set k v = (List.range N).map (fun j : Nat => if j = k then v else c j) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_set, List.getElem_map, List.getElem_range]
    by_cases hi : i = k
    · simp [hi]
    · have hi' : ¬ k = i := fun e => hi e.symm
      simp [hi, hi']

theorem mapM_id {α β : Type} (F : α → Res β) (xs : List α) :
    List.mapM (m := Res) F xs = List.mapM (m := Res) (fun r => r) (xs.map F) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [mapM_cons', List.map_cons, mapM_cons', ih]

theorem mapM_oks {α β : Type} (g : α → β) (xs : List α) : List.mapM (m := Res) (fun a => (Except.ok (g a) : Res β)) xs = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [mapM_cons', ih]; rfl

/-- Terms of the product of a list and a sequence. -/
def co : List Int → (Nat → Int) → Nat → Int
  | [], _, _ => 0
  | c :: f, G, k => c * G k + (match k with | 0 => 0 | j + 1 => co f G j)

theorem co_SS (G : Nat → Int) (f : List Int) : ∀ i, SS (fun j => gd f j * G (i - j)) (i + 1) = co f G i := by
  induction f with
  | nil => intro i; exact SS_zero _ _ (fun k _ => by rw [gd_nil, Int.zero_mul])
  | cons c f ih =>
    intro i
    rw [SS_shift]
    cases i with
    | zero => simp [SS, co, gd_zero]
    | succ i =>
      show gd (c :: f) 0 * G (i + 1 - 0) + _ = c * G (i + 1) + co f G i
      rw [gd_zero, ← ih i]
      congr 1
      apply SS_congr
      intro k _
      rw [gd_succ, Nat.add_sub_add_right]

theorem gd_append (a b : List Int) (k : Nat) : gd (a ++ b) k = if k < a.length then gd a k else gd b (k - a.length) := by
  simp only [gd, List.getD, List.getElem?_append]
  split <;> rfl

theorem gd_drop (a : List Int) (n k : Nat) : gd (a.drop n) k = gd a (n + k) := by
  simp only [gd, List.getD, List.getElem?_drop]

theorem gd_take (a : List Int) (n k : Nat) (h : k < n) : gd (a.take n) k = gd a k := by
  simp only [gd, List.getD, List.getElem?_take, if_pos h]

theorem gd_rep (n k : Nat) : gd (List.replicate n 0) k = 0 := by
  by_cases h : k < n
  · rw [gd_in _ _ (by simpa using h)]; simp
  · exact gd_out _ _ (by simp; omega)

theorem gd_scale (c : Int) (g : List Int) (k : Nat) : gd (g.map (fun x => x * c)) k = gd g k * c := by
  by_cases h : k < g.length
  · rw [gd_in _ _ (by simpa using h), gd_in _ _ h]; simp
  · rw [gd_out _ _ (by simp; omega), gd_out _ _ (by omega), Int.zero_mul]

theorem gd_scale_zeros (c : Int) (g : List Int) (j k : Nat) : gd (g.map (fun x => x * c) ++ List.replicate j 0) k = gd g k * c := by
  rw [gd_append]
  split
  · exact gd_scale c g k
  · rename_i h
    rw [gd_rep, gd_out g k (by simpa using h), Int.zero_mul]

theorem gd_mapr (c : Nat → Int) (N k : Nat) (h : k < N) : gd ((List.range N).map c) k = c k := by
  rw [gd_in _ _ (by simpa using h)]; simp

theorem ext_gd (a b : List Int) (h : a.length = b.length) (e : ∀ k, k < a.length → gd a k = gd b k) : a = b := by
  apply List.ext_getElem h
  intro k h1 h2
  rw [← gd_in a k h1, ← gd_in b k h2]
  exact e k h1

theorem sub_gd (a b : List Int) (h : a.length = b.length) :
    (List.zip a b).map (fun t => t.1 - t.2) = (List.range a.length).map (fun x => gd a x - gd b x) := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    have h3 : i < a.length := by simpa using h2
    simp only [List.getElem_map, List.getElem_zip, List.getElem_range]
    rw [gd_in a i h3, gd_in b i (by omega)]

theorem cons_gd (r : List Int) (n : Nat) (h : r.length = n + 1) : r = gd r 0 :: (List.range n).map (fun x => gd r (x + 1)) := by
  cases r with
  | nil => simp at h
  | cons a r =>
    congr 1
    apply ext_gd
    · simpa using h
    · intro k hk
      rw [gd_mapr _ _ _ (by simp at h; omega), gd_succ]

/-- A list without its leading zeros. -/
def sp : List Int → List Int
  | [] => []
  | c :: f => if c = 0 then sp f else c :: f

def zc : List Int → Nat
  | [] => 0
  | c :: f => if c = 0 then zc f + 1 else 0

theorem sp_drop (f : List Int) : f.drop (zc f) = sp f := by
  induction f with
  | nil => rfl
  | cons c f ih => by_cases h : c = 0 <;> simp [zc, sp, h, ih]

theorem sp_len (f : List Int) : (sp f).length ≤ f.length := by
  rw [← sp_drop]; simp

theorem sp_zero (f : List Int) : sp (0 :: f) = sp f := by simp [sp]
theorem sp_ne (c : Int) (f : List Int) (h : ¬ c = 0) : sp (c :: f) = c :: f := by simp [sp, h]

theorem sp_head (f : List Int) (h : sp f ≠ []) : ¬ gd (sp f) 0 = 0 := by
  induction f with
  | nil => exact absurd rfl h
  | cons c f ih =>
    by_cases hc : c = 0
    · simp only [sp, hc, if_true] at h ⊢; exact ih h
    · rw [sp_ne c f hc, gd_zero]; exact hc

open Prog in
theorem strip_sp {F : Type} [Flt F] (E : Ext F) (f : List Int) (K : Option Unit) : Old.dup_strip E f K = .ok (sp f) := by
  have key : ∀ (f : List Int) (i : Int), loopStep (ρ := Empty) (fun (st : Int) (cf : Int) => (if ¬(cf = (0 : Int)) then .ok (.stop st) else .ok (.next (st + 1)) : Res (Step Int Empty))) i f =
      .ok (.inl (i + (zc f : Int))) := by
    intro f
    induction f with
    | nil => intro i; simp [loopStep, zc]
    | cons c f ih =>
      intro i
      by_cases h : c = 0
      · simp only [loopStep, h, not_true_eq_false, if_false, ih, zc, if_true]
        congr 2
        omega
      · simp [loopStep, h, zc]
  unfold Old.dup_strip
  cases f with
  | nil => simp [sp]
  | cons c f =>
    have hl : ¬ len (c :: f) = 0 := by have := len_nonneg f; simp; omega
    have g0 : pyGet (c :: f) 0 = .ok c := by
      rw [get_gd _ 0 (by omega) (by simp)]; simp [gd]
    simp only [hl, not_true_eq_false, not_false_eq_true, if_false, g0, ok_bind, pure_eq_ok]
    by_cases h : c = 0
    · simp only [h, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
      rw [key, ok_bind]
      simp only
      rw [slice_from _ _ (by omega)]
      have : ((0 : Int) + (zc (0 :: f) : Int)).toNat = zc (0 :: f) := by omega
      rw [this, sp_drop]
    · simp only [h, not_false_eq_true, decide_true, if_true]
      rw [sp_ne c f h]

open Prog in
theorem sub_same {F : Type} [Flt F] (E : Ext F) (a b : List Int) (K : Unit) (h : a.length = b.length) (h0 : 0 < a.length) :
    Old.dup_sub E a b K = .ok (sp ((List.range a.length).map (fun x => gd a x - gd b x))) := by
  have la : len a = (a.length : Int) := rfl
  have lb : len b = (b.length : Int) := rfl
  have h1 : ¬ len a = 0 := by omega
  have h2 : ¬ len b = 0 := by omega
  have h3 : len a - 1 = len b - 1 := by omega
  unfold Old.dup_sub Old.dup_degree_for0
  simp only [h1, h2, h3, not_true_eq_false, not_false_eq_true, if_true, if_false, strip_sp, pure_eq_ok, ok_bind]
  rw [← sub_gd a b h]


open Prog in
/-- One pass of the loop of the original. -/
def OB {F : Type} [Flt F] (E : Ext F) (g : List Int) (K : Unit) (dg lc_g : Int) (st'3 : List Int × List Int × Int) :
    Res (Step (List Int × List Int × Int) (List Int × List Int)) := do
          let q := st'3.1
          let r := st'3.2.1
          let dr := st'3.2.2
          let u'5 ← Old.dup_LC E r K
          let lc_r : Int := u'5
          let u'6 ← NL.pyMod lc_r lc_g
          if ¬(u'6 = (0 : Int)) then do
            pure (.stop (q, r, dr))
          else do
            let u'7 ← E.ring_exquo lc_r lc_g
            let c : Int := u'7
            let j : Int := (dr - dg)
            let u'8 ← Old.dup_add_term E q c j K
            let q : (List Int) := u'8
            let h : (List Int) := (Old.dup_mul_term E g c j K)
            let u'9 ← Old.dup_sub E r h K
            let r : (List Int) := u'9
            let tup'1 : (Int × Int) := (dr, (Old.dup_degree_for0 E r))
            let _dr : Int := tup'1.1
            let dr : Int := tup'1.2
            if dr < dg then do
              pure (.stop (q, r, dr))
            else do
              if ¬(dr < _dr) then do
                let u'10 ← (.error (.other "PolynomialDivisionFailed") : NL.Res ((List Int) × (List Int)))
                pure (.ret u'10)
              else do
                pure (.next (q, r, dr))

open Prog in
/-- One pass of the loop of the new version. -/
def NB {F : Type} [Flt F] (E : Ext F) (g : List Int) (n k lc : Int) (st'3 : List Int × List Int) (i : Int) :
    Res (Step (List Int × List Int) (List Int)) := do
          let h := st'3.1
          let q := st'3.2
          let u'5 ← NL.pyGet h (0 : Int)
          let a : Int := u'5
          if (¬(a = (0 : Int))) ∨ (¬(¬(i = (0 : Int)))) then do
            let u'6 ← NL.pyMod a lc
            if ¬(u'6 = (0 : Int)) then do
              if ¬(i = (0 : Int)) then do
                pure (.ret (q ++ (List.replicate (Int.toNat (n - i)) (0 : Int))))
              else do
                pure (.ret ([] : (List Int)))
            else do
              let u'7 ← E.ring_exquo a lc
              let c : Int := u'7
              if (¬(¬(a = (0 : Int)))) ∨ (¬((c * lc) = a)) then do
                let u'8 ← (.error (.other "PolynomialDivisionFailed") : NL.Res (List Int))
                pure (.ret u'8)
              else do
                let m : Int := (min k (n - i))
                let u'11 ← List.mapM (m := NL.Res) (fun j => (do
                  let u'9 ← NL.pyGet h j
                  let u'10 ← NL.pyGet g j
                  pure (u'9 - (c * u'10)))) (NL.pyRange (1 : Int) m)
                let h : (List Int) := (u'11 ++ (NL.pySlice h (some m) (none : (Option Int))))
                let q : (List Int) := (q ++ ([c] : (List Int)))
                pure (.next (h, q))
          else do
            let h : (List Int) := (NL.pySlice h (some (1 : Int)) (none : (Option Int)))
            let q : (List Int) := (q ++ ([(0 : Int)] : (List Int)))
            pure (.next (h, q))

def postO (s : (List Int × List Int × Int) ⊕ (List Int × List Int)) : Res (List Int) :=
  match s with
  | .inl s => .ok s.1
  | .inr r => .ok r.1

def postN (s : (List Int × List Int) ⊕ List Int) : Res (List Int) :=
  match s with
  | .inl s => .ok s.2
  | .inr r => .ok r

open Prog in
theorem old_eq {F : Type} [Flt F] (E : Ext F) (f g : List Int) (K : Unit) (d : Nat) (hg : g.length = d + 1) (hf : d < f.length) :
    Old.dup_quo E f g K = (whileStep (OB E g K (d : Int) (gd g 0)) ([], f, len f - 1) >>= postO) := by
  have lf : len f = (f.length : Int) := rfl
  have lg : len g = (g.length : Int) := rfl
  have a1 : ¬ len g = 0 := by omega
  have a2 : len g - 1 = (d : Int) := by omega
  have a3 : ¬ len f - 1 < (d : Int) := by omega
  have hLC : Old.dup_LC E g K = .ok (gd g 0) := by
    unfold Old.dup_LC
    simp only [a1, not_true_eq_false, not_false_eq_true, if_false]
    rw [get_gd g 0 (by omega) (by simp; omega)]
    rfl
  have key : Old.dup_quo E f g K = (((Old.dup_rr_div E f g K >>= fun u => pure u) >>= fun u => pure u.1) : Res (List Int)) := by
    simp only [Old.dup_quo, Old.dup_div]
  rw [key]
  unfold Old.dup_rr_div Old.dup_degree_for0
  simp only [a1, a2, a3, not_true_eq_false, not_false_eq_true, if_false, hLC, ok_bind]
  show ((whileStep (OB E g K (d : Int) (gd g 0)) ([], f, len f - 1) >>= _) >>= _) >>= _ = _
  cases whileStep (OB E g K (d : Int) (gd g 0)) ([], f, len f - 1) with
  | error e => rfl
  | ok s => cases s <;> rfl

open Prog in
theorem new_eq {F : Type} [Flt F] (E : Ext F) (f g : List Int) (K : Unit) (d n : Nat) (hg : g.length = d + 1) (hf : f.length = n + d) (hn : 1 ≤ n) :
    New.dup_quo E f g K = (loopStep (NB E g (n : Int) ((d + 1 : Nat) : Int) (gd g 0)) (f.take n, []) (pyRange 0 (n : Int)) >>= postN) := by
  have lf : len f = (f.length : Int) := rfl
  have lg : len g = (g.length : Int) := rfl
  have a1 : ¬ len g = 0 := by omega
  have a2 : len f - len g + 1 = (n : Int) := by omega
  have a3 : ¬ (n : Int) < 1 := by omega
  have a4 : len g = ((d + 1 : Nat) : Int) := by omega
  have key : New.dup_quo E f g K = ((New._dup_quo_ints E f g K >>= fun u => pure u) : Res (List Int)) := by
    simp only [New.dup_quo]
  rw [key]
  unfold New._dup_quo_ints
  simp only [a1, a2, a3, not_true_eq_false, not_false_eq_true, if_false]
  rw [get_gd g 0 (by omega) (by simp; omega), slice_to _ _ (by omega), a4]
  simp only [ok_bind, Int.toNat_zero, Int.toNat_natCast]
  show (loopStep (NB E g (n : Int) ((d + 1 : Nat) : Int) (gd g 0)) (f.take n, []) (pyRange 0 (n : Int)) >>= _) >>= _ = _
  cases loopStep (NB E g (n : Int) ((d + 1 : Nat) : Int) (gd g 0)) (f.take n, []) (pyRange 0 (n : Int)) with
  | error e => rfl
  | ok s => cases s <;> rfl

/-- What is left after a step, without the leading term. -/
def nx (L g : List Int) (c : Int) (N : Nat) : List Int := (List.range N).map (fun x => gd L (x + 1) - c * gd g (x + 1))

open Prog in
/-- The loop of the original, which only runs while the remainder is long enough. -/
def TT {F : Type} [Flt F] (E : Ext F) (g : List Int) (K : Unit) (d : Nat) (q r : List Int) : Res (List Int) :=
  if len r ≤ (d : Int) then .ok q else whileStep (OB E g K (d : Int) (gd g 0)) (q, r, len r - 1) >>= postO

open Prog in
theorem T_step {F : Type} [Flt F] (E : Ext F) (g : List Int) (K : Unit) (d m : Nat) (q r : List Int) (q2 : Int → List Int)
    (hg : g.length = d + 1) (hr : r.length = m + d + 1) (hadd : ∀ c, ¬ c = 0 → Old.dup_add_term E q c (m : Int) K = .ok (q2 c)) :
    (whileStep (OB E g K (d : Int) (gd g 0)) (q, r, len r - 1) >>= postO) =
      (pyMod (gd r 0) (gd g 0) >>= fun u => if ¬ u = 0 then .ok q else E.ring_exquo (gd r 0) (gd g 0) >>= fun c =>
        if gd r 0 = 0 ∨ ¬ c * gd g 0 = gd r 0 then .error (.other "PolynomialDivisionFailed") else TT E g K d (q2 c) (sp (nx r g c (m + d)))) := by
  have lr : len r = (r.length : Int) := rfl
  have lg : len g = (g.length : Int) := rfl
  have a1 : ¬ len r = 0 := by omega
  have a2 : ¬ len g = 0 := by omega
  have a3 : len r - 1 - (d : Int) = (m : Int) := by omega
  have hLC : Old.dup_LC E r K = .ok (gd r 0) := by
    unfold Old.dup_LC
    simp only [a1, not_true_eq_false, not_false_eq_true, if_false]
    rw [get_gd r 0 (by omega) (by simp; omega)]
    rfl
  rw [whileStep_unfold]
  cases hm : pyMod (gd r 0) (gd g 0) with
  | error e =>
    have : OB E g K (d : Int) (gd g 0) (q, r, len r - 1) = .error e := by
      unfold OB; simp only [hLC, ok_bind, hm, error_bind]
    rw [this]; rfl
  | ok u =>
    have hlc : ¬ gd g 0 = 0 := by
      intro h; rw [h] at hm; simp [pyMod] at hm
    by_cases hu : u = 0
    · subst hu
      cases hx : E.ring_exquo (gd r 0) (gd g 0) with
      | error e =>
        have : OB E g K (d : Int) (gd g 0) (q, r, len r - 1) = .error e := by
          unfold OB; simp only [hLC, ok_bind, hm, hx, error_bind, not_true_eq_false, if_false]
        rw [this]; rfl
      | ok c =>
        simp only [ok_bind, not_true_eq_false, if_false]
        by_cases hc : c = 0
        · subst hc
          have h1 : Old.dup_add_term E q 0 (m : Int) K = .ok q := by simp [Old.dup_add_term]
          have h2 : Old.dup_mul_term E g 0 (m : Int) K = [] := by simp [Old.dup_mul_term]
          have h3 : Old.dup_sub E r [] K = .ok r := by simp [Old.dup_sub, a1]
          have a4 : ¬ len r - 1 < (d : Int) := by omega
          have : OB E g K (d : Int) (gd g 0) (q, r, len r - 1) = .error (.other "PolynomialDivisionFailed") := by
            unfold OB
            simp only [hLC, ok_bind, hm, hx, not_true_eq_false, if_false, a3, h1, h2, h3, Old.dup_degree_for0, a4, Int.lt_irrefl, not_false_eq_true, if_true, error_bind]
          rw [this]
          have : gd r 0 = 0 ∨ ¬ 0 * gd g 0 = gd r 0 := by rw [Int.zero_mul]; omega
          rw [if_pos this]; rfl
        · have h2 : Old.dup_mul_term E g c (m : Int) K = g.map (fun x => x * c) ++ List.replicate m 0 := by
            unfold Old.dup_mul_term
            simp only [hc, a2, not_true_eq_false, not_false_eq_true, or_self, if_false, Int.toNat_natCast]
          have h3 : Old.dup_sub E r (g.map (fun x => x * c) ++ List.replicate m 0) K = .ok (sp ((gd r 0 - c * gd g 0) :: nx r g c (m + d))) := by
            rw [sub_same E r _ K (by simp; omega) (by omega), hr, List.range_succ_eq_map, List.map_cons, List.map_map]
            simp only [gd_scale_zeros, nx, Function.comp_def, Nat.succ_eq_add_one, Int.mul_comm c]
          by_cases hz : c * gd g 0 = gd r 0
          · have ha : ¬ gd r 0 = 0 := by
              rw [← hz]; intro h
              rcases Int.mul_eq_zero.mp h with h | h
              · exact hc h
              · exact hlc h
            have : ¬ (gd r 0 = 0 ∨ ¬ c * gd g 0 = gd r 0) := by simp [ha, hz]
            rw [if_neg this]
            have h4 : sp ((gd r 0 - c * gd g 0) :: nx r g c (m + d)) = sp (nx r g c (m + d)) := by
              rw [hz, Int.sub_self, sp_zero]
            rw [h4] at h3
            generalize hr' : sp (nx r g c (m + d)) = r' at h3
            have hl : len r' ≤ (m : Int) + d := by
              have := sp_len (nx r g c (m + d))
              rw [hr'] at this
              have e : (nx r g c (m + d)).length = m + d := by simp [nx]
              have lr' : len r' = (r'.length : Int) := rfl
              omega
            unfold TT
            by_cases hs : len r' ≤ (d : Int)
            · have a5 : len r' - 1 < (d : Int) := by omega
              have : OB E g K (d : Int) (gd g 0) (q, r, len r - 1) = .ok (.stop (q2 c, r', len r' - 1)) := by
                unfold OB
                simp only [hLC, ok_bind, hm, hx, not_true_eq_false, if_false, a3, hadd c hc, h2, h3, Old.dup_degree_for0, a5, if_true, pure_eq_ok]
              rw [this, if_pos hs]; rfl
            · have a5 : ¬ len r' - 1 < (d : Int) := by omega
              have a6 : len r' - 1 < len r - 1 := by omega
              have : OB E g K (d : Int) (gd g 0) (q, r, len r - 1) = .ok (.next (q2 c, r', len r' - 1)) := by
                unfold OB
                simp only [hLC, ok_bind, hm, hx, not_true_eq_false, if_false, a3, hadd c hc, h2, h3, Old.dup_degree_for0, a5, a6, pure_eq_ok]
              rw [this, if_neg hs]
          · have : gd r 0 = 0 ∨ ¬ c * gd g 0 = gd r 0 := .inr hz
            rw [if_pos this]
            have hd : ¬ gd r 0 - c * gd g 0 = 0 := by omega
            rw [sp_ne _ _ hd] at h3
            have hl : len ((gd r 0 - c * gd g 0) :: nx r g c (m + d)) = len r := by
              rw [lr, hr]; simp [len, nx]
            have a5 : ¬ len r - 1 < (d : Int) := by omega
            have : OB E g K (d : Int) (gd g 0) (q, r, len r - 1) = .error (.other "PolynomialDivisionFailed") := by
              unfold OB
              simp only [hLC, ok_bind, hm, hx, not_true_eq_false, if_false, a3, hadd c hc, h2, h3, Old.dup_degree_for0, hl, a5, Int.lt_irrefl, not_false_eq_true, if_true, error_bind]
            rw [this]; rfl
    · have : OB E g K (d : Int) (gd g 0) (q, r, len r - 1) = .ok (.stop (q, r, len r - 1)) := by
        unfold OB; simp only [hLC, ok_bind, hm, hu, not_false_eq_true, if_true, pure_eq_ok]
      rw [this]
      simp only [ok_bind, hu, not_false_eq_true, if_true]
      rfl

theorem row_new (L g : List Int) (c : Int) (d m : Nat) (hg : g.length = d + 1) (hL : L.length = m + d + 1) (mm : Int) (hmm : mm = min ((d + 1 : Nat) : Int) ((m + 1 : Nat) : Int)) :
    ((pyRange 1 mm).map (fun j => gd L j.toNat - c * gd g j.toNat)) ++ (L.take (m + 1)).drop mm.toNat = (nx L g c (m + d)).take m := by
  apply ext_gd
  · simp [pyRange, nx]; omega
  · intro k hk
    have hk' : k < m := by simp [pyRange] at hk; omega
    rw [gd_take _ _ _ hk', nx, gd_mapr _ _ _ (by omega), gd_append]
    split
    · rename_i h
      have h' : k < (mm - 1).toNat := by simpa [pyRange] using h
      rw [pyRange, List.map_map, gd_mapr _ _ _ h']
      have e : (1 + (k : Int)).toNat = k + 1 := by omega
      simp only [Function.comp, e]
    · rename_i h
      have h' : ¬ k < (mm - 1).toNat := by simpa [pyRange] using h
      have hl : ((pyRange 1 mm).map (fun j => gd L j.toNat - c * gd g j.toNat)).length = (mm - 1).toNat := by simp [pyRange]
      have e : mm.toNat + (k - (mm - 1).toNat) = k + 1 := by omega
      rw [hl, gd_drop, e, gd_take _ _ _ (by omega), gd_out g (k + 1) (by omega), Int.mul_zero, Int.sub_zero]

open Prog in
theorem N_step {F : Type} [Flt F] (E : Ext F) (g : List Int) (d m i : Nat) (L qn : List Int) (rest : List Int)
    (hg : g.length = d + 1) (hL : L.length = m + d + 1) (hc : ¬ gd L 0 = 0 ∨ i = 0) :
    (loopStep (NB E g ((i + m + 1 : Nat) : Int) ((d + 1 : Nat) : Int) (gd g 0)) (L.take (m + 1), qn) ((i : Int) :: rest) >>= postN) =
      (pyMod (gd L 0) (gd g 0) >>= fun u => if ¬ u = 0 then .ok (if ¬ i = 0 then qn ++ List.replicate (m + 1) 0 else []) else E.ring_exquo (gd L 0) (gd g 0) >>= fun c =>
        if gd L 0 = 0 ∨ ¬ c * gd g 0 = gd L 0 then .error (.other "PolynomialDivisionFailed") else
          loopStep (NB E g ((i + m + 1 : Nat) : Int) ((d + 1 : Nat) : Int) (gd g 0)) ((nx L g c (m + d)).take m, qn ++ [c]) rest >>= postN) := by
  have h0 : pyGet (L.take (m + 1)) 0 = .ok (gd L 0) := by
    rw [get_gd _ 0 (by omega) (by simp; omega), Int.toNat_zero, gd_take _ _ _ (by omega)]
  have a0 : ¬ gd L 0 = 0 ∨ ¬¬ (i : Int) = 0 := by omega
  have a1 : (((i + m + 1 : Nat) : Int) - (i : Int)) = ((m + 1 : Nat) : Int) := by omega
  rw [loopStep]
  cases hm : pyMod (gd L 0) (gd g 0) with
  | error e =>
    have : NB E g ((i + m + 1 : Nat) : Int) ((d + 1 : Nat) : Int) (gd g 0) (L.take (m + 1), qn) (i : Int) = .error e := by
      unfold NB; simp only [h0, ok_bind, if_pos a0, hm, error_bind]
    rw [this]; rfl
  | ok u =>
    by_cases hu : u = 0
    · subst hu
      cases hx : E.ring_exquo (gd L 0) (gd g 0) with
      | error e =>
        have : NB E g ((i + m + 1 : Nat) : Int) ((d + 1 : Nat) : Int) (gd g 0) (L.take (m + 1), qn) (i : Int) = .error e := by
          unfold NB; simp only [h0, ok_bind, if_pos a0, hm, hx, error_bind, not_true_eq_false, if_false]
        rw [this]; rfl
      | ok c =>
        simp only [ok_bind, not_true_eq_false, if_false]
        by_cases hz : gd L 0 = 0 ∨ ¬ c * gd g 0 = gd L 0
        · have hz' : ¬¬ gd L 0 = 0 ∨ ¬ c * gd g 0 = gd L 0 := by omega
          have : NB E g ((i + m + 1 : Nat) : Int) ((d + 1 : Nat) : Int) (gd g 0) (L.take (m + 1), qn) (i : Int) = .error (.other "PolynomialDivisionFailed") := by
            unfold NB; simp only [h0, ok_bind, if_pos a0, hm, hx, error_bind, not_true_eq_false, if_false, if_pos hz']
          rw [this, if_pos hz]; rfl
        · have hz' : ¬ (¬¬ gd L 0 = 0 ∨ ¬ c * gd g 0 = gd L 0) := by omega
          have hrow := row_new L g c d m hg hL _ rfl
          have hmap : List.mapM (m := Res) (fun j => pyGet (L.take (m + 1)) j >>= fun x => pyGet g j >>= fun y => .ok (x - c * y))
              (pyRange 1 (min ((d + 1 : Nat) : Int) ((m + 1 : Nat) : Int))) = .ok ((pyRange 1 (min ((d + 1 : Nat) : Int) ((m + 1 : Nat) : Int))).map (fun j => gd L j.toNat - c * gd g j.toNat)) := by
            rw [mapM_congr (g := fun j => .ok (gd L j.toNat - c * gd g j.toNat)) _ (by
              intro j hj
              have hj := mem_range _ _ _ hj
              rw [get_gd _ j (by omega) (by simp; omega), gd_take _ _ _ (by omega), ok_bind, get_gd g j (by omega) (by omega)]; rfl)]
            rw [mapM_oks]
          have : NB E g ((i + m + 1 : Nat) : Int) ((d + 1 : Nat) : Int) (gd g 0) (L.take (m + 1), qn) (i : Int) = .ok (.next ((nx L g c (m + d)).take m, qn ++ [c])) := by
            unfold NB
            simp only [h0, ok_bind, if_pos a0, hm, hx, not_true_eq_false, if_false, if_neg hz', a1, pure_eq_ok]
            rw [hmap, ok_bind, slice_from _ _ (by omega), hrow]
          rw [this, if_neg hz]
    · by_cases hi : i = 0
      · have hi' : (i : Int) = 0 := by omega
        have : NB E g ((i + m + 1 : Nat) : Int) ((d + 1 : Nat) : Int) (gd g 0) (L.take (m + 1), qn) (i : Int) = .ok (.ret []) := by
          unfold NB; simp only [h0, ok_bind, if_pos a0, hm]; simp only [hu, not_false_eq_true, if_true, hi', not_true_eq_false, if_false, pure_eq_ok]
        rw [this]
        simp only [ok_bind, hu, not_false_eq_true, if_true, hi, not_true_eq_false, if_false]
        rfl
      · have hi' : ¬ (i : Int) = 0 := by omega
        have : NB E g ((i + m + 1 : Nat) : Int) ((d + 1 : Nat) : Int) (gd g 0) (L.take (m + 1), qn) (i : Int) = .ok (.ret (qn ++ List.replicate (m + 1) 0)) := by
          unfold NB; simp only [h0, ok_bind, if_pos a0, hm]; simp only [hu, not_false_eq_true, if_true, hi', a1, Int.toNat_natCast, pure_eq_ok]
        rw [this]
        simp only [ok_bind, hu, not_false_eq_true, if_true, hi]
        rfl

open Prog in
theorem add_mid {F : Type} [Flt F] (E : Ext F) (K : Unit) (qn : List Int) (m : Nat) (c : Int) (hq : 1 ≤ qn.length) (hc : ¬ c = 0) :
    Old.dup_add_term E (qn ++ List.replicate (m + 1) 0) c (m : Int) K = .ok ((qn ++ [c]) ++ List.replicate m 0) := by
  have l : len (qn ++ List.replicate (m + 1) (0 : Int)) = (qn.length : Int) + m + 1 := by simp [len]; omega
  have a1 : ¬ (m : Int) = (qn.length : Int) + m + 1 - 1 := by omega
  have a2 : ¬ (qn.length : Int) + m + 1 ≤ (m : Int) := by omega
  have a3 : (qn.length : Int) + m + 1 - m - 1 = (qn.length : Int) := by omega
  unfold Old.dup_add_term
  simp only [hc, l, a1, a2, a3, not_true_eq_false, not_false_eq_true, if_false]
  rw [get_gd _ _ (by omega) (by simp), slice_to _ _ (by omega), slice_from _ _ (by omega)]
  have e : ((qn.length : Int) + 1).toNat = qn.length + 1 := by omega
  rw [e, Int.toNat_natCast, gd_append, if_neg (Nat.lt_irrefl _), gd_rep, ok_bind, Int.zero_add, List.replicate_succ]
  simp [List.take_append, List.drop_append]

open Prog in
theorem add_first {F : Type} [Flt F] (E : Ext F) (K : Unit) (m : Nat) (c : Int) (hc : ¬ c = 0) :
    Old.dup_add_term E [] c (m : Int) K = .ok (([] ++ [c]) ++ List.replicate m 0) := by
  have a1 : ¬ (m : Int) = 0 - 1 := by omega
  have a2 : (0 : Int) ≤ (m : Int) := by omega
  unfold Old.dup_add_term
  simp only [hc, len_nil, a1, a2, not_true_eq_false, not_false_eq_true, if_false, if_true, Int.sub_zero, Int.toNat_natCast, pure_eq_ok]
  simp

open Prog in
theorem core {F : Type} [Flt F] (E : Ext F) (g : List Int) (K : Unit) (d : Nat) (hg : g.length = d + 1) (n : Nat) : ∀ (m i : Nat) (L qn : List Int),
    1 ≤ i → n = i + m → L.length = m + d → qn.length = i →
    (loopStep (NB E g (n : Int) ((d + 1 : Nat) : Int) (gd g 0)) (L.take m, qn) ((List.range m).map (fun x : Nat => ((i + x : Nat) : Int))) >>= postN) =
      TT E g K d (qn ++ List.replicate m 0) (sp L) := by
  intro m
  induction m with
  | zero =>
    intro i L qn _ _ hL _
    have := sp_len L
    have h : len (sp L) ≤ (d : Int) := by simp only [len]; omega
    unfold TT
    rw [if_pos h]
    simp [loopStep, postN]
  | succ m ih =>
    intro i L qn hi hn hL hq
    have hidx : (List.range (m + 1)).map (fun x : Nat => ((i + x : Nat) : Int)) = (i : Int) :: (List.range m).map (fun x : Nat => ((i + 1 + x : Nat) : Int)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro x _
      simp only [Function.comp, Nat.succ_eq_add_one]
      omega
    rw [hidx]
    have hL' : L.length = m + d + 1 := by omega
    have hLc := cons_gd L (m + d) hL'
    by_cases h0 : gd L 0 = 0
    · have h1 : pyGet (L.take (m + 1)) 0 = .ok 0 := by
        rw [get_gd _ 0 (by omega) (by simp; omega), Int.toNat_zero, gd_take _ _ _ (by omega), h0]
      have a0 : ¬ (¬ True ∨ ¬¬ (i : Int) = 0) := by
        intro h
        rcases h with h | h
        · exact h trivial
        · omega
      have hs : (L.take (m + 1)).drop 1 = (L.drop 1).take m := by rw [List.drop_take]; rfl
      have : NB E g (n : Int) ((d + 1 : Nat) : Int) (gd g 0) (L.take (m + 1), qn) (i : Int) = .ok (.next ((L.drop 1).take m, qn ++ [0])) := by
        unfold NB
        simp only [h1, ok_bind, pure_eq_ok]
        rw [if_neg a0]
        rw [slice_from _ _ (by omega)]
        show Except.ok (Step.next ((L.take (m + 1)).drop 1, _)) = _
        rw [hs]
      rw [loopStep, this]
      simp only
      rw [ih (i + 1) (L.drop 1) (qn ++ [0]) (by omega) (by omega) (by simp; omega) (by simp; omega)]
      have e1 : sp L = sp (L.drop 1) := by
        cases L with
        | nil => rfl
        | cons a L => rw [gd_zero] at h0; subst h0; rw [sp_zero]; rfl
      rw [e1, List.replicate_succ, List.append_assoc]
      rfl
    · have hn' : n = i + m + 1 := by omega
      subst hn'
      rw [N_step E g d m i L qn _ hg hL' (.inl h0)]
      have hsp : sp L = L := by
        cases L with
        | nil => rfl
        | cons a L => rw [gd_zero] at h0; exact sp_ne a L h0
      have hlong : ¬ len (sp L) ≤ (d : Int) := by rw [hsp]; simp only [len]; omega
      unfold TT
      rw [if_neg hlong, hsp, T_step E g K d m _ L (fun c => (qn ++ [c]) ++ List.replicate m 0) hg hL' (fun c hc => add_mid E K qn m c (by omega) hc)]
      apply bind_congr_right
      intro u _
      have hi0 : ¬ i = 0 := by omega
      by_cases hu : u = 0
      · simp only [hu, not_true_eq_false, if_false]
        apply bind_congr_right
        intro c _
        by_cases hz : gd L 0 = 0 ∨ ¬ c * gd g 0 = gd L 0
        · rw [if_pos hz, if_pos hz]
        · rw [if_neg hz, if_neg hz]
          exact ih (i + 1) (nx L g c (m + d)) (qn ++ [c]) (by omega) (by omega) (by simp [nx]) (by simp; omega)
      · simp only [hu, hi0, not_false_eq_true, if_true]

theorem main : Prog.Statement := by
  intro F _ E f g K
  have lf : len f = (f.length : Int) := rfl
  have lg : len g = (g.length : Int) := rfl
  by_cases hg0 : g.length = 0
  · have a1 : len g = 0 := by omega
    simp [New.dup_quo, New._dup_quo_ints, Old.dup_quo, Old.dup_div, Old.dup_rr_div, a1]
  · obtain ⟨d, hg⟩ : ∃ d, g.length = d + 1 := ⟨g.length - 1, by omega⟩
    by_cases hs : f.length ≤ d
    · have a1 : ¬ len g = 0 := by omega
      have a2 : len f - 1 < len g - 1 := by omega
      have a3 : len f - len g + 1 < 1 := by omega
      simp only [New.dup_quo, New._dup_quo_ints, Old.dup_quo, Old.dup_div, Old.dup_rr_div, Old.dup_degree_for0, a1, a2, a3,
        not_true_eq_false, not_false_eq_true, if_true, if_false, pure_eq_ok, ok_bind]
    · obtain ⟨m, hf⟩ : ∃ m, f.length = m + d + 1 := ⟨f.length - d - 1, by omega⟩
      rw [new_eq E f g K d (m + 1) hg (by omega) (by omega), old_eq E f g K d hg (by omega)]
      have hidx : pyRange 0 ((m + 1 : Nat) : Int) = ((0 : Nat) : Int) :: (List.range m).map (fun x : Nat => ((0 + 1 + x : Nat) : Int)) := by
        have e : (((m + 1 : Nat) : Int) - 0).toNat = m + 1 := by omega
        rw [pyRange, e, List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1
        apply List.map_congr_left
        intro x _
        simp only [Function.comp, Nat.succ_eq_add_one]
        omega
      have hn : m + 1 = 0 + m + 1 := by omega
      rw [hidx]
      have S := N_step E g d m 0 f [] ((List.range m).map (fun x : Nat => ((0 + 1 + x : Nat) : Int))) hg hf (.inr rfl)
      rw [← hn] at S
      rw [S, T_step E g K d m [] f (fun c => ([] ++ [c]) ++ List.replicate m 0) hg hf (fun c hc => add_first E K m c hc)]
      apply bind_congr_right
      intro u _
      by_cases hu : u = 0
      · simp only [hu, not_true_eq_false, if_false]
        apply bind_congr_right
        intro c _
        by_cases hz : gd f 0 = 0 ∨ ¬ c * gd g 0 = gd f 0
        · rw [if_pos hz, if_pos hz]
        · rw [if_neg hz, if_neg hz]
          exact core E g K d hg (m + 1) m (0 + 1) (nx f g c (m + d)) ([] ++ [c]) (by omega) (by omega) (by simp [nx]) (by simp)
      · simp only [hu, not_true_eq_false, not_false_eq_true, if_true, if_false]
