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
theorem strip_sp {F : Type} [Flt F] (E : Ext F) (f : List Int) (K : Option Unit) : Shared.dup_strip E f K = .ok (sp f) := by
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
  unfold Shared.dup_strip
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
    Shared.dup_sub E a b K = .ok (sp ((List.range a.length).map (fun x => gd a x - gd b x))) := by
  have la : len a = (a.length : Int) := rfl
  have lb : len b = (b.length : Int) := rfl
  have h1 : ¬ len a = 0 := by omega
  have h2 : ¬ len b = 0 := by omega
  have h3 : len a - 1 = len b - 1 := by omega
  unfold Shared.dup_sub Shared.dup_degree_for0
  simp only [h1, h2, h3, not_true_eq_false, not_false_eq_true, if_true, if_false, strip_sp, pure_eq_ok, ok_bind]
  rw [← sub_gd a b h]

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


open Prog in
def OPB {F : Type} [Flt F] (E : Ext F) (g : List Int) (K : Unit) (dg lc_g : Int) (st'3 : Int × List Int × Int) :
    Res (Step (Int × List Int × Int) (List Int)) := do
          let N := st'3.1
          let r := st'3.2.1
          let dr := st'3.2.2
          let u'5 ← Shared.dup_LC E r K
          let lc_r : Int := u'5
          let tup'2 : (Int × Int) := ((dr - dg), (N - (1 : Int)))
          let j : Int := tup'2.1
          let N : Int := tup'2.2
          let R : (List Int) := (Shared.dup_mul_ground E r lc_g K)
          let G : (List Int) := (Shared.dup_mul_term E g lc_r j K)
          let u'6 ← Shared.dup_sub E R G K
          let r : (List Int) := u'6
          let tup'3 : (Int × Int) := (dr, (Shared.dup_degree_for0 E r))
          let _dr : Int := tup'3.1
          let dr : Int := tup'3.2
          if dr < dg then do
            pure (.stop (N, r, dr))
          else do
            if ¬(dr < _dr) then do
              let u'7 ← (.error (.other "PolynomialDivisionFailed") : NL.Res (List Int))
              pure (.ret u'7)
            else do
              pure (.next (N, r, dr))

open Prog in
def PF {F : Type} [Flt F] (E : Ext F) (f : (List Int)) (g : (List Int)) (K : Unit) : NL.Res (List Int) := do
  let df : Int := (Shared.dup_degree_for0 E f)
  let dg : Int := (Shared.dup_degree_for0 E g)
  let tup'1 : ((List Int) × Int) := (f, df)
  let r : (List Int) := tup'1.1
  let dr : Int := tup'1.2
  if ¬(¬((NL.len g) = (0 : Int))) then do
    let u'1 ← (.error .zeroDiv : NL.Res (List Int))
    pure u'1
  else do
    if df < dg then do
      pure r
    else do
      let N : Int := ((df - dg) + (1 : Int))
      let u'2 ← Shared.dup_LC E g K
      let lc_g : Int := u'2
      let st'4 ← NL.whileStep (ρ := _) (OPB E g K dg lc_g) (N, r, dr)
      match st'4 with
      | .inl st'4 => do
        let N := st'4.1
        let r := st'4.2.1
        let dr := st'4.2.2
        let u'8 ← NL.pyPow lc_g N
        pure (Shared.dup_mul_ground E r u'8 K)
      | .inr r => pure r

open Prog in
def NPB {F : Type} [Flt F] (E : Ext F) (f g : List Int) (dg lc n : Int) (st'16 : (List Int × Int × Int)) (i : Int) : Res (List Int × Int × Int) := do
            let r := st'16.1
            let b := st'16.2.1
            let m := st'16.2.2
            let u'18 ← NL.pyGet r (0 : Int)
            let c : Int := u'18
            let st'22 ← (if ¬(c = (0 : Int)) then do
                let u'21 ← List.mapM (m := NL.Res) (fun j => (do
                  let u'19 ← NL.pyGet r j
                  let u'20 ← NL.pyGet g j
                  pure ((lc * u'19) - (c * u'20)))) (NL.pyRange (1 : Int) (dg + (1 : Int)))
                let r : (List Int) := u'21
                let b : Int := (b * lc)
                let m : Int := (m - (1 : Int))
                pure (r, b, m)
              else do
                let r : (List Int) := (NL.pySlice r (some (1 : Int)) (none : (Option Int)))
                pure (r, b, m))
            let r := st'22.1
            let b := st'22.2.1
            let m := st'22.2.2
            let st'24 ← (if i < (dg + n) then do
                let u'23 ← NL.pyGet f i
                let r : (List Int) := (r ++ ([(b * u'23)] : (List Int)))
                pure (r)
              else do
                pure (r))
            let r := st'24
            pure (r, b, m)

open Prog in
def NPF {F : Type} [Flt F] (E : Ext F) (f : (List Int)) (g : (List Int)) (K : Unit) : NL.Res (List Int) := do
  let dg : Int := ((NL.len g) - (1 : Int))
  let u'1 ← NL.pyGet g (0 : Int)
  let lc : Int := u'1
  let u'3 ← (if ¬(¬(lc = (0 : Int))) then pure true else (do
  let u'2 ← NL.pyGet f (0 : Int)
  pure (decide (¬(¬(u'2 = (0 : Int)))))) : NL.Res Bool)
  if u'3 = true then do
    let u'4 ← Shared.dup_prem E f g K
    pure u'4
  else do
    let n : Int := ((NL.len f) - dg)
    let st'27 ← (if n = (2 : Int) then do
        let u'5 ← NL.pyGet f (0 : Int)
        let a : Int := u'5
        let u'8 ← (if ¬(dg = (0 : Int)) then (do
          let u'6 ← NL.pyGet f (1 : Int)
          let u'7 ← NL.pyGet g (1 : Int)
          pure ((lc * u'6) - (a * u'7))) else pure (0 : Int) : NL.Res Int)
        let c : Int := u'8
        let a : Int := (a * lc)
        let b : Int := (lc * lc)
        let u'12 ← List.mapM (m := NL.Res) (fun j => (do
          let u'9 ← NL.pyGet f j
          let u'10 ← NL.pyGet g j
          let u'11 ← NL.pyGet g (j - (1 : Int))
          pure (((b * u'9) - (a * u'10)) - (c * u'11)))) (NL.pyRange (2 : Int) (dg + (1 : Int)))
        let r : (List Int) := u'12
        let st'15 ← (if ¬(dg = (0 : Int)) then do
            let u'13 ← NL.pyGet f (-1 : Int)
            let u'14 ← NL.pyGet g (-1 : Int)
            let r : (List Int) := (r ++ ([((b * u'13) - (c * u'14))] : (List Int)))
            pure (r)
          else do
            pure (r))
        let r := st'15
        pure (r)
      else do
        let r : (List Int) := (NL.pySlice f (none : (Option Int)) (some (dg + (1 : Int))))
        let b : Int := (1 : Int)
        let m : Int := n
        let st'17 ← List.foldlM (m := NL.Res) (NPB E f g dg lc n) (r, b, m) (NL.pyRange (dg + (1 : Int)) ((dg + n) + (1 : Int)))
        let r := st'17.1
        let b := st'17.2.1
        let m := st'17.2.2
        let st'26 ← (if (¬(m = (0 : Int))) ∧ (¬(lc = (1 : Int))) then do
            let u'25 ← NL.pyPow lc m
            let b : Int := u'25
            let r : (List Int) := (List.map (fun a => (a * b)) r)
            pure (b, r)
          else do
            pure (b, r))
        let b := st'26.1
        let r := st'26.2
        pure (r))
    let r := st'27
    let u'28 ← Shared.dup_strip E r (some K)
    pure u'28

open Prog in
def OLB {F : Type} [Flt F] (E : Ext F) (K : Unit) (st'6 : (List (List Int) × List Int × List Int × Int × Int × Int × List Int × Int × Int × List Int)) :
    Res (Step (List (List Int) × List Int × List Int × Int × Int × Int × List Int × Int × Int × List Int) Empty) := do
          let R := st'6.1
          let f := st'6.2.1
          let g := st'6.2.2.1
          let m := st'6.2.2.2.1
          let d := st'6.2.2.2.2.1
          let b := st'6.2.2.2.2.2.1
          let h := st'6.2.2.2.2.2.2.1
          let lc := st'6.2.2.2.2.2.2.2.1
          let c := st'6.2.2.2.2.2.2.2.2.1
          let S := st'6.2.2.2.2.2.2.2.2.2
          if ¬((NL.len h) = (0 : Int)) then do
            let k : Int := (Shared.dup_degree_for0 E h)
            let R : (List (List Int)) := (R ++ ([h] : (List (List Int))))
            let tup'8 : ((List Int) × (List Int) × Int × Int) := (g, h, k, (m - k))
            let f : (List Int) := tup'8.1
            let g : (List Int) := tup'8.2.1
            let m : Int := tup'8.2.2.1
            let d : Int := tup'8.2.2.2
            let u'8 ← NL.pyPow c d
            let b : Int := ((-lc) * u'8)
            let u'9 ← Shared.dup_prem E f g K
            let h : (List Int) := u'9
            let u'10 ← Shared.dup_exquo_ground E h b K
            let h : (List Int) := u'10
            let u'11 ← Shared.dup_LC E g K
            let lc : Int := u'11
            let st'17 ← (if (1 : Int) < d then do
                let u'12 ← NL.pyPow c (d - (1 : Int))
                let q : Int := u'12
                let u'13 ← NL.pyPow (-lc) d
                let u'16 ← (let arg'9 := u'13; (do
                  let u'15 ← (let arg'10 := q; (do
                    let u'14 ← NL.pyFloorDiv arg'9 arg'10
                    pure u'14))
                  pure u'15))
                let c : Int := u'16
                pure (c)
              else do
                let c : Int := (-lc)
                pure (c))
            let c := st'17
            let S : (List Int) := (S ++ ([(-c)] : (List Int)))
            pure (.next (R, f, g, m, d, b, h, lc, c, S))
          else do
            pure (.stop (R, f, g, m, d, b, h, lc, c, S))

open Prog in
def OF {F : Type} [Flt F] (E : Ext F) (f : (List Int)) (g : (List Int)) (K : Unit) : NL.Res ((List (List Int)) × (List Int)) := do
  let n : Int := (Shared.dup_degree_for0 E f)
  let m : Int := (Shared.dup_degree_for0 E g)
  let st'1 := (if n < m then
    let tup'6 : ((List Int) × (List Int)) := (g, f)
    let f : (List Int) := tup'6.1
    let g : (List Int) := tup'6.2
    let tup'7 : (Int × Int) := (m, n)
    let n : Int := tup'7.1
    let m : Int := tup'7.2
    (f, g, n, m)
  else
    (f, g, n, m))
  let f := st'1.1
  let g := st'1.2.1
  let n := st'1.2.2.1
  let m := st'1.2.2.2
  if ¬(¬((NL.len f) = (0 : Int))) then do
    pure (([] : (List (List Int))), ([] : (List Int)))
  else do
    if ¬(¬((NL.len g) = (0 : Int))) then do
      pure (([f] : (List (List Int))), ([(1 : Int)] : (List Int)))
    else do
      let R : (List (List Int)) := ([f, g] : (List (List Int)))
      let d : Int := (n - m)
      let u'2 ← NL.pyPow (-1 : Int) (d + (1 : Int))
      let b : Int := u'2
      let u'3 ← Shared.dup_prem E f g K
      let h : (List Int) := u'3
      let h : (List Int) := (Shared.dup_mul_ground E h b K)
      let u'4 ← Shared.dup_LC E g K
      let lc : Int := u'4
      let u'5 ← NL.pyPow lc d
      let c : Int := u'5
      let S : (List Int) := ([(1 : Int), c] : (List Int))
      let c : Int := (-c)
      let st'7 ← NL.whileStep (ρ := Empty) (OLB E K) (R, f, g, m, d, b, h, lc, c, S)
      match st'7 with
      | .inl st'7 => do
        let R := st'7.1
        let f := st'7.2.1
        let g := st'7.2.2.1
        let m := st'7.2.2.2.1
        let d := st'7.2.2.2.2.1
        let b := st'7.2.2.2.2.2.1
        let h := st'7.2.2.2.2.2.2.1
        let lc := st'7.2.2.2.2.2.2.2.1
        let c := st'7.2.2.2.2.2.2.2.2.1
        let S := st'7.2.2.2.2.2.2.2.2.2
        pure (R, S)
      | .inr r => nomatch r

open Prog in
def NLB {F : Type} [Flt F] (E : Ext F) (K : Unit) (st'7 : (List (List Int) × List Int × List Int × Int × Int × List Int × Int × Int × List Int)) :
    Res (Step (List (List Int) × List Int × List Int × Int × Int × List Int × Int × Int × List Int) Empty) := do
          let R := st'7.1
          let f := st'7.2.1
          let g := st'7.2.2.1
          let m := st'7.2.2.2.1
          let d := st'7.2.2.2.2.1
          let h := st'7.2.2.2.2.2.1
          let lc := st'7.2.2.2.2.2.2.1
          let c := st'7.2.2.2.2.2.2.2.1
          let S := st'7.2.2.2.2.2.2.2.2
          if ¬((NL.len h) = (0 : Int)) then do
            let k : Int := ((NL.len h) - (1 : Int))
            let R : (List (List Int)) := (R ++ ([h] : (List (List Int))))
            let tup'6 : ((List Int) × (List Int) × Int × Int) := (g, h, k, (m - k))
            let f : (List Int) := tup'6.1
            let g : (List Int) := tup'6.2.1
            let m : Int := tup'6.2.2.1
            let d : Int := tup'6.2.2.2
            let u'9 ← NL.pyPow c d
            let b : Int := ((-lc) * u'9)
            let u'10 ← New._dup_subresultants_prem E f g K
            let h : (List Int) := u'10
            let u'11 ← Shared.dup_exquo_ground E h b K
            let h : (List Int) := u'11
            let u'12 ← NL.pyGet g (0 : Int)
            let lc : Int := u'12
            let st'16 ← (if (1 : Int) < d then do
                let u'13 ← NL.pyPow c (d - (1 : Int))
                let q : Int := u'13
                let u'14 ← NL.pyPow (-lc) d
                let u'15 ← NL.pyFloorDiv u'14 q
                let c : Int := u'15
                pure (c)
              else do
                let c : Int := (-lc)
                pure (c))
            let c := st'16
            let S : (List Int) := (S ++ ([(-c)] : (List Int)))
            pure (.next (R, f, g, m, d, h, lc, c, S))
          else do
            pure (.stop (R, f, g, m, d, h, lc, c, S))

open Prog in
def NF {F : Type} [Flt F] (E : Ext F) (f : (List Int)) (g : (List Int)) (K : Unit) : NL.Res ((List (List Int)) × (List Int)) := do
  let n : Int := ((NL.len f) - (1 : Int))
  let m : Int := ((NL.len g) - (1 : Int))
  let st'1 := (if n < m then
    let tup'4 : ((List Int) × (List Int)) := (g, f)
    let f : (List Int) := tup'4.1
    let g : (List Int) := tup'4.2
    let tup'5 : (Int × Int) := (m, n)
    let n : Int := tup'5.1
    let m : Int := tup'5.2
    (f, g, n, m)
  else
    (f, g, n, m))
  let f := st'1.1
  let g := st'1.2.1
  let n := st'1.2.2.1
  let m := st'1.2.2.2
  if ¬(¬((NL.len f) = (0 : Int))) then do
    pure (([] : (List (List Int))), ([] : (List Int)))
  else do
    if ¬(¬((NL.len g) = (0 : Int))) then do
      pure (([f] : (List (List Int))), ([(1 : Int)] : (List Int)))
    else do
      let R : (List (List Int)) := ([f, g] : (List (List Int)))
      let d : Int := (n - m)
      let u'2 ← New._dup_subresultants_prem E f g K
      let h : (List Int) := u'2
      let u'3 ← NL.pyMod d (2 : Int)
      let st'4 := (if ¬(¬(u'3 = (0 : Int))) then
          let h : (List Int) := (List.map (fun a => (-a)) h)
          (h)
        else
          (h))
      let h := st'4
      let u'5 ← NL.pyGet g (0 : Int)
      let lc : Int := u'5
      let u'6 ← NL.pyPow lc d
      let c : Int := u'6
      let S : (List Int) := ([(1 : Int), c] : (List Int))
      let c : Int := (-c)
      let st'8 ← NL.whileStep (ρ := Empty) (NLB E K) (R, f, g, m, d, h, lc, c, S)
      match st'8 with
      | .inl st'8 => do
        let R := st'8.1
        let f := st'8.2.1
        let g := st'8.2.2.1
        let m := st'8.2.2.2.1
        let d := st'8.2.2.2.2.1
        let h := st'8.2.2.2.2.2.1
        let lc := st'8.2.2.2.2.2.2.1
        let c := st'8.2.2.2.2.2.2.2.1
        let S := st'8.2.2.2.2.2.2.2.2
        pure (R, S)
      | .inr r => nomatch r

theorem pow_ne (a : Int) (h : ¬ a = 0) (k : Nat) : ¬ a ^ k = 0 := by
  induction k with
  | zero => rw [Int.pow_zero]; omega
  | succ k ih => rw [Int.pow_succ]; exact Int.mul_ne_zero ih h

theorem sp_scale (c : Int) (hc : ¬ c = 0) (r : List Int) : sp (r.map (fun x => x * c)) = (sp r).map (fun x => x * c) := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    by_cases h : a = 0
    · subst h
      rw [List.map_cons, Int.zero_mul, sp_zero, sp_zero, ih]
    · rw [List.map_cons, sp_ne _ _ (Int.mul_ne_zero h hc), sp_ne _ _ h, List.map_cons]

theorem gd_lscale (c : Int) (g : List Int) (k : Nat) : gd (g.map (fun x => c * x)) k = c * gd g k := by
  have : (fun x : Int => c * x) = fun x => x * c := by funext x; exact Int.mul_comm c x
  rw [this, gd_scale, Int.mul_comm]

theorem pow_ok (a N : Int) (h : 0 ≤ N) : pyPow a N = .ok (a ^ N.toNat) := by
  have : ¬ N < 0 := by omega
  simp [pyPow, this]

theorem get_last (xs : List Int) (n : Nat) (h : xs.length = n + 1) : pyGet xs (-1) = .ok (gd xs n) := by
  have a1 : ¬ (0 : Int) ≤ -1 := by omega
  have a2 : -((n + 1 : Nat) : Int) ≤ -1 := by omega
  have a3 : (-1 + ((n + 1 : Nat) : Int)).toNat = n := by omega
  simp only [pyGet, pyPos, h, if_neg a1, if_pos a2, a3]
  rw [List.getElem?_eq_getElem (by omega)]
  simp only
  rw [gd_in xs n (by omega)]

open Prog in
theorem lc_ok {F : Type} [Flt F] (E : Ext F) (r : List Int) (K : Unit) (h : 0 < r.length) : Shared.dup_LC E r K = .ok (gd r 0) := by
  have a1 : ¬ len r = 0 := by simp only [len]; omega
  unfold Shared.dup_LC
  simp only [a1, not_true_eq_false, not_false_eq_true, if_false]
  rw [get_gd r 0 (by omega) (by simp; omega)]
  rfl

open Prog in
theorem mg_ne {F : Type} [Flt F] (E : Ext F) (r : List Int) (c : Int) (K : Unit) (hc : ¬ c = 0) : Shared.dup_mul_ground E r c K = r.map (fun x => x * c) := by
  unfold Shared.dup_mul_ground
  cases r with
  | nil => simp
  | cons a r =>
    have a1 : ¬ len (a :: r) = 0 := by have := len_nonneg r; simp; omega
    simp only [hc, a1, not_true_eq_false, not_false_eq_true, or_self, if_false]

open Prog in
theorem mg_len {F : Type} [Flt F] (E : Ext F) (r : List Int) (c : Int) (K : Unit) : (Shared.dup_mul_ground E r c K).length ≤ r.length := by
  unfold Shared.dup_mul_ground
  split <;> simp

open Prog in
def postP {F : Type} [Flt F] (E : Ext F) (K : Unit) (lc : Int) (s : (Int × List Int × Int) ⊕ List Int) : Res (List Int) :=
  match s with
  | .inl s => pyPow lc s.1 >>= fun u => .ok (Shared.dup_mul_ground E s.2.1 u K)
  | .inr r => .ok r

open Prog in
theorem prem_eq {F : Type} [Flt F] (E : Ext F) (f g : List Int) (K : Unit) (d n : Nat) (hg : g.length = d + 1) (hf : f.length = n + d) (hn : 1 ≤ n) :
    Shared.dup_prem E f g K = (whileStep (OPB E g K (d : Int) (gd g 0)) ((n : Int), f, len f - 1) >>= postP E K (gd g 0)) := by
  have lf : len f = (f.length : Int) := rfl
  have lg : len g = (g.length : Int) := rfl
  have a1 : ¬ len g = 0 := by omega
  have a2 : len g - 1 = (d : Int) := by omega
  have a3 : ¬ len f - 1 < (d : Int) := by omega
  have a4 : len f - 1 - (d : Int) + 1 = (n : Int) := by omega
  have key : Shared.dup_prem E f g K = PF E f g K := rfl
  rw [key]
  unfold PF Shared.dup_degree_for0
  simp only [a1, a2, a3, a4, not_true_eq_false, not_false_eq_true, if_false, lc_ok E g K (by omega), ok_bind]
  cases whileStep (OPB E g K (d : Int) (gd g 0)) ((n : Int), f, len f - 1) with
  | error e => rfl
  | ok s => cases s <;> rfl

/-- What is left after a step, without the leading term. -/
def nxp (r g : List Int) (lc : Int) (M : Nat) : List Int := (List.range M).map (fun x => gd r (x + 1) * lc - gd g (x + 1) * gd r 0)

open Prog in
/-- The loop of the original, which only runs while the remainder is long enough. -/
def TP {F : Type} [Flt F] (E : Ext F) (g : List Int) (K : Unit) (d : Nat) (r : List Int) (N : Int) : Res (List Int) :=
  if len r ≤ (d : Int) then pyPow (gd g 0) N >>= fun u => .ok (Shared.dup_mul_ground E r u K)
  else whileStep (OPB E g K (d : Int) (gd g 0)) (N, r, len r - 1) >>= postP E K (gd g 0)

open Prog in
theorem TP_short {F : Type} [Flt F] (E : Ext F) (g : List Int) (K : Unit) (d : Nat) (r : List Int) (N : Int) (hlc : ¬ gd g 0 = 0) (hr : r.length ≤ d) (hN : 0 ≤ N) :
    TP E g K d (sp r) N = .ok (sp (r.map (fun x => x * gd g 0 ^ N.toNat))) := by
  have := sp_len r
  have h : len (sp r) ≤ (d : Int) := by simp only [len]; omega
  unfold TP
  rw [if_pos h, pow_ok _ _ hN, ok_bind, mg_ne E _ _ K (pow_ne _ hlc _), sp_scale _ (pow_ne _ hlc _)]

open Prog in
theorem TP_step {F : Type} [Flt F] (E : Ext F) (g : List Int) (K : Unit) (d m : Nat) (r : List Int) (N : Int) (hg : g.length = d + 1)
    (hr : r.length = m + d + 1) (hlc : ¬ gd g 0 = 0) (h0 : ¬ gd r 0 = 0) :
    TP E g K d r N = TP E g K d (sp (nxp r g (gd g 0) (m + d))) (N - 1) := by
  have lr : len r = (r.length : Int) := rfl
  have lg : len g = (g.length : Int) := rfl
  have a2 : ¬ len g = 0 := by omega
  have a3 : len r - 1 - (d : Int) = (m : Int) := by omega
  have a4 : ¬ len r ≤ (d : Int) := by omega
  have h2 : Shared.dup_mul_term E g (gd r 0) (m : Int) K = g.map (fun x => x * gd r 0) ++ List.replicate m 0 := by
    unfold Shared.dup_mul_term
    simp only [h0, a2, not_true_eq_false, not_false_eq_true, or_self, if_false, Int.toNat_natCast]
  have h3 : Shared.dup_sub E (r.map (fun x => x * gd g 0)) (g.map (fun x => x * gd r 0) ++ List.replicate m 0) K = .ok (sp (nxp r g (gd g 0) (m + d))) := by
    rw [sub_same E _ _ K (by simp; omega) (by simp; omega), List.length_map, hr, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [gd_scale_zeros, gd_scale]
    have e : gd r 0 * gd g 0 - gd g 0 * gd r 0 = 0 := by rw [Int.mul_comm (gd r 0)]; omega
    rw [e, sp_zero]
    rfl
  generalize hr' : sp (nxp r g (gd g 0) (m + d)) = r' at h3 ⊢
  have hl : len r' ≤ (m : Int) + d := by
    have := sp_len (nxp r g (gd g 0) (m + d))
    rw [hr'] at this
    have e : (nxp r g (gd g 0) (m + d)).length = m + d := by simp [nxp]
    have lr' : len r' = (r'.length : Int) := rfl
    omega
  unfold TP
  rw [if_neg a4, whileStep_unfold]
  by_cases hs : len r' ≤ (d : Int)
  · have a5 : len r' - 1 < (d : Int) := by omega
    have : OPB E g K (d : Int) (gd g 0) (N, r, len r - 1) = .ok (.stop (N - 1, r', len r' - 1)) := by
      unfold OPB
      simp only [lc_ok E r K (by omega), ok_bind, mg_ne E r _ K hlc, a3, h2, h3, Shared.dup_degree_for0, a5, if_true, pure_eq_ok]
    rw [this, if_pos hs]; rfl
  · have a5 : ¬ len r' - 1 < (d : Int) := by omega
    have a6 : len r' - 1 < len r - 1 := by omega
    have : OPB E g K (d : Int) (gd g 0) (N, r, len r - 1) = .ok (.next (N - 1, r', len r' - 1)) := by
      unfold OPB
      simp only [lc_ok E r K (by omega), ok_bind, mg_ne E r _ K hlc, a3, h2, h3, Shared.dup_degree_for0, a5, a6, not_true_eq_false, if_false, pure_eq_ok]
    rw [this, if_neg hs]

open Prog in
theorem TP_len {F : Type} [Flt F] (E : Ext F) (g : List Int) (K : Unit) (d : Nat) (hg : g.length = d + 1) (hlc : ¬ gd g 0 = 0) : ∀ (k : Nat) (r : List Int) (N : Int),
    r.length ≤ k → (¬ gd r 0 = 0 ∨ r.length ≤ d) → ∀ x, TP E g K d r N = .ok x → x.length ≤ d := by
  intro k
  induction k with
  | zero =>
    intro r N hk _ x hx
    have h : len r ≤ (d : Int) := by simp only [len]; omega
    unfold TP at hx
    rw [if_pos h] at hx
    cases hp : pyPow (gd g 0) N with
    | error e => rw [hp] at hx; cases hx
    | ok u =>
      rw [hp, ok_bind] at hx
      cases hx
      have := mg_len E r u K
      omega
  | succ k ih =>
    intro r N hk h0 x hx
    by_cases hs : r.length ≤ d
    · have h : len r ≤ (d : Int) := by simp only [len]; omega
      unfold TP at hx
      rw [if_pos h] at hx
      cases hp : pyPow (gd g 0) N with
      | error e => rw [hp] at hx; cases hx
      | ok u =>
        rw [hp, ok_bind] at hx
        cases hx
        have := mg_len E r u K
        omega
    · have h0' : ¬ gd r 0 = 0 := by
        rcases h0 with h | h
        · exact h
        · exact absurd h hs
      obtain ⟨m, hm⟩ : ∃ m, r.length = m + d + 1 := ⟨r.length - d - 1, by omega⟩
      rw [TP_step E g K d m r N hg hm hlc h0'] at hx
      have l1 := sp_len (nxp r g (gd g 0) (m + d))
      have e : (nxp r g (gd g 0) (m + d)).length = m + d := by simp [nxp]
      refine ih _ _ (by omega) ?_ x hx
      by_cases hz : sp (nxp r g (gd g 0) (m + d)) = []
      · right; rw [hz]; simp
      · left; exact sp_head _ hz

open Prog in
theorem prem_len {F : Type} [Flt F] (E : Ext F) (f g : List Int) (K : Unit) (d n : Nat) (hg : g.length = d + 1) (hf : f.length = n + d) (hn : 1 ≤ n)
    (x : List Int) (hx : Shared.dup_prem E f g K = .ok x) : x.length ≤ d := by
  have lf : len f = (f.length : Int) := rfl
  have lg : len g = (g.length : Int) := rfl
  have a1 : ¬ len f ≤ (d : Int) := by omega
  have a2 : ¬ len g = 0 := by omega
  have a3 : ¬ len f = 0 := by omega
  have a4 : ¬ len f - 1 < (d : Int) := by omega
  rw [prem_eq E f g K d n hg hf hn] at hx
  by_cases hlc : gd g 0 = 0
  · rw [whileStep_unfold] at hx
    by_cases h0 : gd f 0 = 0
    · have a5 : (0 : Int) - 1 < (d : Int) := by omega
      have : OPB E g K (d : Int) (gd g 0) ((n : Int), f, len f - 1) = .ok (.stop ((n : Int) - 1, [], 0 - 1)) := by
        unfold OPB
        simp only [lc_ok E f K (by omega), ok_bind, hlc, h0, Shared.dup_mul_ground, Shared.dup_mul_term, Shared.dup_sub, Shared.dup_neg, not_true_eq_false, not_false_eq_true, true_or, if_true,
          len_nil, List.map_nil, pure_eq_ok, Shared.dup_degree_for0, a5]
      rw [this] at hx
      simp only [ok_bind, postP] at hx
      cases hp : pyPow (gd g 0) ((n : Int) - 1) with
      | error e => rw [hp] at hx; cases hx
      | ok u =>
        rw [hp, ok_bind] at hx
        cases hx
        have := mg_len E [] u K
        simp at this
        simp [this]
    · have : OPB E g K (d : Int) (gd g 0) ((n : Int), f, len f - 1) = .error (.other "PolynomialDivisionFailed") := by
        have l : ∀ j : Int, j = ((n - 1 : Nat) : Int) → len (List.map (fun coeff : Int => -coeff) (List.map (fun cf => cf * gd f 0) g ++ List.replicate (Int.toNat j) 0)) = len f := by
          intro j hj; subst hj; simp [len]; omega
        unfold OPB
        simp only [lc_ok E f K (by omega), ok_bind, hlc, h0, a2, Shared.dup_mul_ground, Shared.dup_mul_term, Shared.dup_sub, Shared.dup_neg, not_true_eq_false, not_false_eq_true, true_or, or_self, if_true, if_false,
          len_nil, pure_eq_ok, Shared.dup_degree_for0]
        rw [l _ (by omega)]
        simp only [a4, Int.lt_irrefl, not_false_eq_true, if_true, if_false, error_bind]
      rw [this] at hx
      cases hx
  · by_cases h0 : gd f 0 = 0
    · have : OPB E g K (d : Int) (gd g 0) ((n : Int), f, len f - 1) = .error (.other "PolynomialDivisionFailed") := by
        have l : len (f.map (fun x => x * gd g 0)) = len f := by simp
        unfold OPB
        simp only [lc_ok E f K (by omega), ok_bind, h0, mg_ne E f _ K hlc, Shared.dup_mul_term, Shared.dup_sub, l, a3, not_true_eq_false, not_false_eq_true, true_or, if_true, if_false,
          len_nil, pure_eq_ok, Shared.dup_degree_for0, a4, Int.lt_irrefl, error_bind]
      rw [whileStep_unfold, this] at hx
      cases hx
    · refine TP_len E g K d hg hlc f.length f (n : Int) (Nat.le_refl _) (.inl h0) x ?_
      unfold TP
      rw [if_neg a1]
      exact hx

/-! ### The new pseudo-remainder -/

open Prog in
def finP {F : Type} [Flt F] (E : Ext F) (K : Unit) (lc : Int) (st : List Int × Int × Int) : Res (List Int) :=
  (if ¬ st.2.2 = 0 ∧ ¬ lc = 1 then pyPow lc st.2.2 >>= fun u => .ok (st.1.map (fun a => a * u)) else .ok st.1) >>= fun r => Shared.dup_strip E r (some K)

open Prog in
theorem finP_eq {F : Type} [Flt F] (E : Ext F) (K : Unit) (lc : Int) (w : List Int) (b N : Int) (hN : 0 ≤ N) :
    finP E K lc (w, b, N) = .ok (sp (w.map (fun x => x * lc ^ N.toNat))) := by
  unfold finP
  by_cases h : ¬ N = 0 ∧ ¬ lc = 1
  · simp only [if_pos h, pow_ok _ _ hN, ok_bind, strip_sp]
  · simp only [if_neg h, ok_bind, strip_sp]
    have : lc ^ N.toNat = 1 := by
      by_cases h1 : N = 0
      · subst h1; exact Int.pow_zero _
      · have : lc = 1 := by
          by_cases h2 : lc = 1
          · exact h2
          · exact absurd ⟨h1, h2⟩ h
        rw [this, Int.one_pow]
    rw [this]
    have e : (fun x : Int => x * 1) = id := by funext x; simp
    rw [e, List.map_id]

/-- The window after a pass with a leading term that is not zero. -/
def r1 (w g : List Int) (d : Nat) : List Int := (List.range d).map (fun x => gd g 0 * gd w (x + 1) - gd w 0 * gd g (x + 1))

open Prog in
theorem NPB_ne {F : Type} [Flt F] (E : Ext F) (f g w : List Int) (d n i : Nat) (b N : Int) (hg : g.length = d + 1) (hw : w.length = d + 1) (h0 : ¬ gd w 0 = 0)
    (hf : f.length = n + d) :
    NPB E f g (d : Int) (gd g 0) (n : Int) (w, b, N) (i : Int) =
      .ok (if i < d + n then r1 w g d ++ [b * gd g 0 * gd f i] else r1 w g d, b * gd g 0, N - 1) := by
  have hmap : List.mapM (m := Res) (fun j => pyGet w j >>= fun x => pyGet g j >>= fun y => .ok (gd g 0 * x - gd w 0 * y)) (pyRange 1 ((d : Int) + 1)) = .ok (r1 w g d) := by
    rw [mapM_congr (g := fun j => .ok (gd g 0 * gd w j.toNat - gd w 0 * gd g j.toNat)) _ (by
      intro j hj
      have hj := mem_range _ _ _ hj
      rw [get_gd w j (by omega) (by omega), ok_bind, get_gd g j (by omega) (by omega)]; rfl)]
    rw [mapM_oks]
    have e : ((d : Int) + 1 - 1).toNat = d := by omega
    rw [pyRange, e, List.map_map, r1]
    congr 1
    apply List.map_congr_left
    intro x _
    have e : (1 + (x : Int)).toNat = x + 1 := by omega
    simp only [Function.comp, e]
  have hw0 : pyGet w 0 = .ok (gd w 0) := get_gd w 0 (by omega) (by simp; omega)
  unfold NPB
  simp only [hw0, ok_bind, h0, not_false_eq_true, if_true, pure_eq_ok, hmap]
  by_cases hi : i < d + n
  · have hi' : (i : Int) < (d : Int) + (n : Int) := by omega
    rw [if_pos hi, if_pos hi', get_gd f _ (by omega) (by omega), Int.toNat_natCast]
    rfl
  · have hi' : ¬ (i : Int) < (d : Int) + (n : Int) := by omega
    rw [if_neg hi, if_neg hi']
    rfl

open Prog in
theorem NPB_eq {F : Type} [Flt F] (E : Ext F) (f g w : List Int) (d n i : Nat) (b N : Int) (hw : w.length = d + 1) (h0 : gd w 0 = 0) (hf : f.length = n + d) :
    NPB E f g (d : Int) (gd g 0) (n : Int) (w, b, N) (i : Int) = .ok (if i < d + n then w.drop 1 ++ [b * gd f i] else w.drop 1, b, N) := by
  have hw0 : pyGet w 0 = .ok 0 := by
    rw [get_gd w 0 (by omega) (by simp; omega)]
    show Except.ok (gd w 0) = Except.ok 0
    rw [h0]
  have hs : pySlice w (some 1) none = w.drop 1 := slice_from w 1 (by omega)
  unfold NPB
  simp only [hw0, ok_bind, not_true_eq_false, if_false, pure_eq_ok, hs]
  by_cases hi : i < d + n
  · have hi' : (i : Int) < (d : Int) + (n : Int) := by omega
    rw [if_pos hi, if_pos hi', get_gd f _ (by omega) (by omega), Int.toNat_natCast]
    rfl
  · have hi' : ¬ (i : Int) < (d : Int) + (n : Int) := by omega
    rw [if_neg hi, if_neg hi']
    rfl

theorem rest_split (f : List Int) (b : Int) (j : Nat) (h : j < f.length) :
    (f.drop j).map (fun x => b * x) = b * gd f j :: (f.drop (j + 1)).map (fun x => b * x) := by
  rw [List.drop_eq_getElem_cons h, List.map_cons, gd_in f j h]

theorem nxp_window (f g w : List Int) (b : Int) (d t j : Nat) (hg : g.length = d + 1) (hw : w.length = d + 1) (hj : f.length = j + t) :
    nxp (w ++ (f.drop j).map (fun x => b * x)) g (gd g 0) (t + d) = r1 w g d ++ (f.drop j).map (fun x => b * gd g 0 * x) := by
  have z : gd (w ++ (f.drop j).map (fun x => b * x)) 0 = gd w 0 := by rw [gd_append, if_pos (by omega)]
  apply ext_gd
  · simp [nxp, r1]; omega
  · intro k hk
    have hk' : k < t + d := by simpa [nxp] using hk
    have l : (r1 w g d).length = d := by simp [r1]
    rw [nxp, gd_mapr _ _ _ hk', gd_append (r1 w g d), l, z, gd_append w, hw]
    by_cases h : k < d
    · have h' : k + 1 < d + 1 := by omega
      rw [if_pos h, if_pos h', r1, gd_mapr _ _ _ h, Int.mul_comm (gd w (k + 1)), Int.mul_comm (gd g (k + 1))]
    · have h' : ¬ k + 1 < d + 1 := by omega
      have e : k + 1 - (d + 1) = k - d := by omega
      rw [if_neg h, if_neg h', e, gd_lscale, gd_lscale, gd_out g (k + 1) (by omega), Int.zero_mul, Int.sub_zero,
        Int.mul_assoc, Int.mul_assoc, Int.mul_comm (gd g 0)]

open Prog in
theorem loopP {F : Type} [Flt F] (E : Ext F) (f g : List Int) (K : Unit) (d n : Nat) (hg : g.length = d + 1) (hf : f.length = n + d) (hlc : ¬ gd g 0 = 0) :
    ∀ (t s : Nat) (w : List Int) (b N : Int), n = s + t + 1 → w.length = d + 1 → (t : Int) + 1 ≤ N →
    (List.foldlM (m := Res) (NPB E f g (d : Int) (gd g 0) (n : Int)) (w, b, N) ((List.range (t + 1)).map (fun x : Nat => ((d + 1 + s + x : Nat) : Int))) >>= finP E K (gd g 0)) =
      TP E g K d (sp (w ++ (f.drop (d + 1 + s)).map (fun x => b * x))) N := by
  intro t
  induction t with
  | zero =>
    intro s w b N hn hw hN
    have hidx : (List.range (0 + 1)).map (fun x : Nat => ((d + 1 + s + x : Nat) : Int)) = [((d + 1 + s : Nat) : Int)] := rfl
    have hi : ¬ d + 1 + s < d + n := by omega
    have hd : f.drop (d + 1 + s) = [] := List.drop_of_length_le (by omega)
    rw [hidx, foldlM_cons, hd, List.map_nil, List.append_nil]
    by_cases h0 : gd w 0 = 0
    · rw [NPB_eq E f g w d n _ b N hw h0 hf, if_neg hi, ok_bind, foldlM_nil, ok_bind, finP_eq E K _ _ _ _ (by omega)]
      have e : sp w = sp (w.drop 1) := by
        cases w with
        | nil => rfl
        | cons a w => rw [gd_zero] at h0; subst h0; rw [sp_zero]; rfl
      rw [e, TP_short E g K d _ N hlc (by simp; omega) (by omega)]
    · rw [NPB_ne E f g w d n _ b N hg hw h0 hf, if_neg hi, ok_bind, foldlM_nil, ok_bind, finP_eq E K _ _ _ _ (by omega)]
      have e : sp w = w := by
        cases w with
        | nil => rfl
        | cons a w => rw [gd_zero] at h0; exact sp_ne a w h0
      have q := nxp_window f g w b d 0 (d + 1 + s) hg hw (by omega)
      rw [hd, List.map_nil, List.map_nil, List.append_nil, List.append_nil] at q
      rw [e, TP_step E g K d 0 w N hg (by omega) hlc h0, q, TP_short E g K d _ _ hlc (by simp [r1]) (by omega)]
  | succ t ih =>
    intro s w b N hn hw hN
    have hidx : (List.range (t + 1 + 1)).map (fun x : Nat => ((d + 1 + s + x : Nat) : Int)) =
        ((d + 1 + s : Nat) : Int) :: (List.range (t + 1)).map (fun x : Nat => ((d + 1 + (s + 1) + x : Nat) : Int)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro x _
      simp only [Function.comp, Nat.succ_eq_add_one]
      omega
    have hi : d + 1 + s < d + n := by omega
    have es : d + 1 + (s + 1) = d + 1 + s + 1 := by omega
    rw [hidx, foldlM_cons]
    by_cases h0 : gd w 0 = 0
    · rw [NPB_eq E f g w d n _ b N hw h0 hf, if_pos hi, ok_bind, ih (s + 1) _ b N (by omega) (by simp; omega) (by omega), es,
        rest_split f b (d + 1 + s) (by omega)]
      cases w with
      | nil => simp at hw
      | cons a w =>
        rw [gd_zero] at h0; subst h0
        rw [List.cons_append, sp_zero]
        simp
    · rw [NPB_ne E f g w d n _ b N hg hw h0 hf, if_pos hi, ok_bind, ih (s + 1) _ _ _ (by omega) (by simp [r1]) (by omega), es]
      have z : gd (w ++ (f.drop (d + 1 + s)).map (fun x => b * x)) 0 = gd w 0 := by rw [gd_append, if_pos (by omega)]
      have e : sp (w ++ (f.drop (d + 1 + s)).map (fun x => b * x)) = w ++ (f.drop (d + 1 + s)).map (fun x => b * x) := by
        cases w with
        | nil => simp at hw
        | cons a w => rw [gd_zero] at h0; exact sp_ne a _ h0
      rw [e, TP_step E g K d (t + 1) _ N hg (by simp; omega) hlc (by rw [z]; exact h0),
        nxp_window f g w b d (t + 1) (d + 1 + s) hg hw (by omega), rest_split f (b * gd g 0) (d + 1 + s) (by omega)]
      simp

/-- The remainder after two steps, in one go. -/
def two (f g : List Int) (d : Nat) : List Int :=
  (List.range d).map (fun x => gd g 0 * gd g 0 * gd f (x + 2) - gd f 0 * gd g 0 * gd g (x + 2) - (gd g 0 * gd f 1 - gd f 0 * gd g 1) * gd g (x + 1))

open Prog in
theorem two_ok {F : Type} [Flt F] (E : Ext F) (f g : List Int) (K : Unit) (d : Nat) (hg : g.length = d + 1) (hf : f.length = 2 + d) (hlc : ¬ gd g 0 = 0) (h0 : ¬ gd f 0 = 0) :
    TP E g K d f 2 = .ok (sp (two f g d)) := by
  have e1 : ∀ x, x < 1 + d → gd (nxp f g (gd g 0) (1 + d)) x = gd f (x + 1) * gd g 0 - gd g (x + 1) * gd f 0 := by
    intro x hx; rw [nxp, gd_mapr _ _ _ hx]
  have l1 : (nxp f g (gd g 0) (1 + d)).length = 0 + d + 1 := by simp [nxp]; omega
  rw [TP_step E g K d 1 f 2 hg (by omega) hlc h0]
  generalize nxp f g (gd g 0) (1 + d) = r at e1 l1
  have c0 := e1 0 (by omega)
  have cc : gd g 0 * gd f 1 - gd f 0 * gd g 1 = gd r 0 := by rw [c0, Int.mul_comm (gd g 0), Int.mul_comm (gd f 0)]
  have entry : ∀ x, x < d → gd g 0 * gd g 0 * gd f (x + 2) - gd f 0 * gd g 0 * gd g (x + 2) - gd r 0 * gd g (x + 1) =
      gd r (x + 1) * gd g 0 - gd g (x + 1) * gd r 0 := by
    intro x hx
    rw [e1 (x + 1) (by omega), show x + 1 + 1 = x + 2 from rfl]
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have t1 : (2 : Int) - 1 = 1 := rfl
  have t2 : (1 : Int) - 1 = 0 := rfl
  have t3 : (1 : Int).toNat = 1 := rfl
  have t4 : (0 : Int).toNat = 0 := rfl
  unfold two
  rw [cc, t1]
  by_cases hr : gd r 0 = 0
  · have e : sp r = sp (r.drop 1) := by
      cases r with
      | nil => rfl
      | cons a r => rw [gd_zero] at hr; subst hr; rw [sp_zero]; rfl
    rw [e, TP_short E g K d _ 1 hlc (by simp; omega) (by omega), t3, Int.pow_one]
    congr 2
    apply ext_gd
    · simp; omega
    · intro k hk
      have hk' : k < d := by simp at hk; omega
      rw [gd_scale, gd_drop, gd_mapr _ _ _ hk', entry k hk', hr, Int.mul_zero, Int.sub_zero, Nat.add_comm 1 k]
  · have e : sp r = r := by
      cases r with
      | nil => rfl
      | cons a r => rw [gd_zero] at hr; exact sp_ne a r hr
    rw [e, TP_step E g K d 0 r 1 hg l1 hlc hr, t2, TP_short E g K d _ 0 hlc (by simp [nxp]) (by omega), t4, Int.pow_zero]
    congr 2
    apply ext_gd
    · simp [nxp]
    · intro k hk
      have hk' : k < d := by simpa [nxp] using hk
      rw [gd_scale, Int.mul_one, nxp, gd_mapr _ _ _ (by omega), gd_mapr _ _ _ hk', entry k hk']

open Prog in
theorem prem_new {F : Type} [Flt F] (E : Ext F) (f g : List Int) (K : Unit) (d n : Nat) (hg : g.length = d + 1) (hf : f.length = n + d) (hn : 1 ≤ n) :
    New._dup_subresultants_prem E f g K = Shared.dup_prem E f g K := by
  have lf : len f = (f.length : Int) := rfl
  have lg : len g = (g.length : Int) := rfl
  have a2 : len g - 1 = (d : Int) := by omega
  have a3 : len f - (d : Int) = (n : Int) := by omega
  have a4 : ¬ len f ≤ (d : Int) := by omega
  have g0 : pyGet g 0 = .ok (gd g 0) := get_gd g 0 (by omega) (by simp; omega)
  have f0 : pyGet f 0 = .ok (gd f 0) := get_gd f 0 (by omega) (by simp; omega)
  have key : New._dup_subresultants_prem E f g K = NPF E f g K := rfl
  rw [key]
  unfold NPF
  simp only [g0, f0, a2, a3, ok_bind]
  by_cases hlc : gd g 0 = 0
  · simp [hlc]
  by_cases h0 : gd f 0 = 0
  · simp [hlc, h0]
  have O : Shared.dup_prem E f g K = TP E g K d f (n : Int) := by
    rw [prem_eq E f g K d n hg hf hn]
    unfold TP
    rw [if_neg a4]
  rw [O]
  simp only [hlc, h0, not_true_eq_false, not_false_eq_true, if_false, pure_eq_ok, ok_bind, decide_false, Bool.false_eq_true, strip_sp]
  by_cases h2 : (n : Int) = 2
  · have hn2 : n = 2 := by omega
    subst hn2
    have t : ((2 : Nat) : Int) = 2 := rfl
    rw [t, two_ok E f g K d hg hf hlc h0]
    simp only [if_true]
    cases d with
    | zero =>
      have e : pyRange 2 (((0 : Nat) : Int) + 1) = [] := rfl
      have e' : pyRange 2 1 = [] := rfl
      simp [e, e', mapM_nil', two]
    | succ d =>
      have nz : ¬ ((d + 1 : Nat) : Int) = 0 := by omega
      have f1 : pyGet f 1 = .ok (gd f 1) := get_gd f 1 (by omega) (by simp; omega)
      have g1 : pyGet g 1 = .ok (gd g 1) := get_gd g 1 (by omega) (by simp; omega)
      simp only [nz, not_false_eq_true, if_true, f1, g1, ok_bind, get_last f (d + 2) (by omega), get_last g (d + 1) (by omega)]
      rw [mapM_congr (g := fun j => .ok (gd g 0 * gd g 0 * gd f j.toNat - gd f 0 * gd g 0 * gd g j.toNat - (gd g 0 * gd f 1 - gd f 0 * gd g 1) * gd g (j - 1).toNat)) _ (by
        intro j hj
        have hj := mem_range _ _ _ hj
        rw [get_gd f j (by omega) (by omega), ok_bind, get_gd g j (by omega) (by omega), ok_bind, get_gd g (j - 1) (by omega) (by omega)]; rfl)]
      rw [mapM_oks]
      simp only [ok_bind]
      congr 2
      have e : (((d + 1 : Nat) : Int) + 1 - 2).toNat = d := by omega
      rw [pyRange, e, List.map_map, two, List.range_succ, List.map_append, List.map_cons, List.map_nil]
      congr 1
      · apply List.map_congr_left
        intro x _
        have k1 : (2 + (x : Int)).toNat = x + 2 := by omega
        have k2 : (2 + (x : Int) - 1).toNat = x + 1 := by omega
        simp only [Function.comp, k1, k2]
      · rw [gd_out g (d + 2) (by omega), Int.mul_zero, Int.sub_zero]
  · simp only [h2, if_false]
    obtain ⟨t, ht⟩ : ∃ t, n = 0 + t + 1 := ⟨n - 1, by omega⟩
    have L := loopP E f g K d n hg hf hlc t 0 (f.take (d + 1)) 1 (n : Int) ht (by simp; omega) (by omega)
    have e1 : f.take (d + 1) ++ (f.drop (d + 1 + 0)).map (fun x => 1 * x) = f := by
      have : (fun x : Int => 1 * x) = id := by funext x; simp
      rw [this, List.map_id, Nat.add_zero, List.take_append_drop]
    have e2 : sp f = f := by
      cases f with
      | nil => rfl
      | cons a f => rw [gd_zero] at h0; exact sp_ne a f h0
    have e3 : pyRange ((d : Int) + 1) ((d : Int) + (n : Int) + 1) = (List.range (t + 1)).map (fun x : Nat => ((d + 1 + 0 + x : Nat) : Int)) := by
      have : ((d : Int) + (n : Int) + 1 - ((d : Int) + 1)).toNat = t + 1 := by omega
      rw [pyRange, this]
      apply List.map_congr_left
      intro x _
      omega
    have e4 : ((d : Int) + 1).toNat = d + 1 := by omega
    rw [e1, e2] at L
    rw [← L, e3, slice_to _ _ (by omega), e4]
    generalize List.foldlM (m := Res) (NPB E f g (d : Int) (gd g 0) (n : Int)) _ _ = z
    cases z with
    | error e => rfl
    | ok st =>
      simp only [ok_bind, finP, strip_sp]
      by_cases hc : ¬ st.2.2 = 0 ∧ ¬ gd g 0 = 1
      · simp only [if_pos hc]
        cases pyPow (gd g 0) st.2.2 <;> rfl
      · simp only [if_neg hc]; rfl

open Prog in
theorem exquo_len {F : Type} [Flt F] (E : Ext F) (h : List Int) (c : Int) (K : Unit) (x : List Int) (hx : Shared.dup_exquo_ground E h c K = .ok x) : x.length = h.length := by
  unfold Shared.dup_exquo_ground at hx
  simp only [pure_eq_ok, bind_ok_right] at hx
  split at hx
  · cases hx
  · split at hx
    · cases hx; rfl
    · exact mapM_len _ _ _ hx

theorem neg_one_pow (k : Nat) : (-1 : Int) ^ (k + 1) = if k % 2 = 0 then -1 else 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Int.pow_succ, ih]
    by_cases h : k % 2 = 0
    · have : ¬ (k + 1) % 2 = 0 := by omega
      rw [if_pos h, if_neg this]; rfl
    · have : (k + 1) % 2 = 0 := by omega
      rw [if_neg h, if_pos this]; rfl

open Prog in
theorem sign_eq {F : Type} [Flt F] (E : Ext F) (h : List Int) (K : Unit) (k : Nat) :
    Shared.dup_mul_ground E h ((-1) ^ (k + 1)) K = if ¬¬ Int.fmod (k : Int) 2 = 0 then h.map (fun a => -a) else h := by
  have e : Int.fmod (k : Int) 2 = ((k % 2 : Nat) : Int) := by rw [Int.fmod_eq_emod_of_nonneg _ (by omega)]; omega
  rw [e, neg_one_pow]
  by_cases hk : k % 2 = 0
  · have : ¬¬ ((k % 2 : Nat) : Int) = 0 := by omega
    rw [if_pos hk, if_pos this, mg_ne E h _ K (by omega)]
    apply List.map_congr_left
    intro x _
    omega
  · have : ¬ ¬¬ ((k % 2 : Nat) : Int) = 0 := by omega
    rw [if_neg hk, if_neg this, mg_ne E h _ K (by omega)]
    have e : (fun x : Int => x * 1) = id := by funext x; simp
    rw [e, List.map_id]

abbrev SO := List (List Int) × List Int × List Int × Int × Int × Int × List Int × Int × Int × List Int
abbrev SN := List (List Int) × List Int × List Int × Int × Int × List Int × Int × Int × List Int

def RR (s : SO) (t : SN) : Prop :=
  t = (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2) ∧
    s.2.2.2.2.2.2.1.length < s.2.2.1.length

def QQ (s : SO) (t : SN) : Prop := s.1 = t.1 ∧ s.2.2.2.2.2.2.2.2.2 = t.2.2.2.2.2.2.2.2

open Prog in
theorem body_match {F : Type} [Flt F] (E : Ext F) (K : Unit) (s : SO) (t : SN) (h : RR s t) : Match RR QQ Eq (OLB E K s) (NLB E K t) := by
  obtain ⟨R, f, g, m, d, b, h, lc, c, S⟩ := s
  obtain ⟨rfl, hlen⟩ := h
  simp only at hlen
  unfold OLB NLB
  by_cases hh : len h = 0
  · simp only [hh, not_true_eq_false, if_false, pure_eq_ok]
    exact .stop ⟨rfl, rfl⟩
  · have lh : len h = (h.length : Int) := rfl
    obtain ⟨d', hd'⟩ : ∃ d', h.length = d' + 1 := ⟨h.length - 1, by omega⟩
    obtain ⟨n', hn'⟩ : ∃ n', g.length = n' + d' := ⟨g.length - d', by omega⟩
    have P := prem_new E g h K d' n' hd' hn' (by omega)
    have h0 : pyGet h 0 = .ok (gd h 0) := get_gd h 0 (by omega) (by simp; omega)
    simp only [hh, not_false_eq_true, if_true, pure_eq_ok, bind_ok_right, P, lc_ok E h K (by omega), h0, ok_bind, Shared.dup_degree_for0]
    cases pyPow c (m - (len h - 1)) with
    | error e => exact .error
    | ok u =>
      simp only [ok_bind]
      cases hp : Shared.dup_prem E g h K with
      | error e => exact .error
      | ok h1 =>
        simp only [ok_bind]
        cases hx : Shared.dup_exquo_ground E h1 (-lc * u) K with
        | error e => exact .error
        | ok h2 =>
          simp only [ok_bind]
          have l1 := prem_len E g h K d' n' hd' hn' (by omega) h1 hp
          have l2 := exquo_len E h1 _ K h2 hx
          generalize (if 1 < m - (len h - 1) then _ else _ : Res Int) = z
          cases z with
          | error e => exact .error
          | ok c' => exact .next ⟨rfl, by simp only; omega⟩

theorem main : Prog.Statement := by
  intro F _ E f g K _
  have k1 : Old.dup_inner_subresultants E f g K = OF E f g K := rfl
  have k2 : New.dup_inner_subresultants E f g K = NF E f g K := by
    simp only [New.dup_inner_subresultants, pure_eq_ok, bind_ok_right]
    rfl
  rw [k1, k2]
  unfold OF NF Shared.dup_degree_for0
  obtain ⟨f', g', hT, hle⟩ : ∃ f' g', (if len f - 1 < len g - 1 then (g, f, len g - 1, len f - 1) else (f, g, len f - 1, len g - 1)) = (f', g', len f' - 1, len g' - 1) ∧ len g' ≤ len f' := by
    by_cases h : len f - 1 < len g - 1
    · exact ⟨g, f, by rw [if_pos h], by omega⟩
    · exact ⟨f, g, by rw [if_neg h], by omega⟩
  simp only [hT]
  have lf : len f' = (f'.length : Int) := rfl
  have lg : len g' = (g'.length : Int) := rfl
  by_cases hf : len f' = 0
  · simp only [hf, not_true_eq_false, not_false_eq_true, if_true]
  by_cases hg : len g' = 0
  · simp only [hf, hg, not_true_eq_false, not_false_eq_true, if_true, if_false]
  simp only [hf, hg, not_true_eq_false, not_false_eq_true, if_false]
  obtain ⟨d, hd⟩ : ∃ d, g'.length = d + 1 := ⟨g'.length - 1, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, f'.length = (k + 1) + d := ⟨f'.length - d - 1, by omega⟩
  have ed : len f' - 1 - (len g' - 1) = (k : Int) := by omega
  have g0 : pyGet g' 0 = .ok (gd g' 0) := get_gd g' 0 (by omega) (by simp; omega)
  have ek : ((k : Int) + 1).toNat = k + 1 := by omega
  rw [ed, prem_new E f' g' K d (k + 1) hd hk (by omega), pow_ok (-1) _ (by omega), ok_bind, ek, g0, lc_ok E g' K (by omega)]
  simp only [ok_bind]
  cases hp : Shared.dup_prem E f' g' K with
  | error e => rfl
  | ok h =>
    have l := prem_len E f' g' K d (k + 1) hd hk (by omega) h hp
    have m2 : pyMod (k : Int) 2 = .ok (Int.fmod (k : Int) 2) := rfl
    simp only [ok_bind, m2, sign_eq]
    generalize hh2 : (if ¬¬ Int.fmod (k : Int) 2 = 0 then h.map (fun a => -a) else h) = h2
    have l2 : h2.length = h.length := by rw [← hh2]; split <;> simp
    rw [pow_ok _ _ (by omega)]
    simp only [ok_bind]
    rcases whileStep_rel RR QQ _ _ (show RR ([f', g'], f', g', len g' - 1, (k : Int), (-1) ^ (k + 1), h2, gd g' 0, -(gd g' 0 ^ (k : Int).toNat), [1, gd g' 0 ^ (k : Int).toNat]) _ from
        ⟨rfl, by simp only; omega⟩) (body_match E K) with ⟨s', t', h1, h2, q1, q2⟩ | ⟨r, _, _⟩ | ⟨e, h1, h2⟩
    · simp only at h2
      rw [h1, h2]
      simp only [ok_bind, pure_eq_ok, q1, q2]
    · exact nomatch r
    · simp only at h2
      rw [h1, h2]; rfl
