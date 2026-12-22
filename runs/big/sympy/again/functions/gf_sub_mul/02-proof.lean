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

/-- A number with the terms of a sequence as its digits. -/
def EV (B : Int) : (Nat → Int) → Nat → Int
  | _, 0 => 0
  | h, N + 1 => h 0 + B * EV B (fun k => h (k + 1)) N

theorem EV_zero (B : Int) (N : Nat) : EV B (fun _ => 0) N = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [EV, ih]; simp

theorem EV_add (B c : Int) (N : Nat) : ∀ h g : Nat → Int, EV B (fun k => h k + c * g k) N = EV B h N + c * EV B g N := by
  induction N with
  | zero => intro h g; simp [EV]
  | succ N ih =>
    intro h g
    simp only [EV]
    rw [ih (fun k => h (k + 1)) (fun k => g (k + 1))]
    simp only [Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega

def pk (B : Int) (f : List Int) : Int := f.foldr (fun c a => a * B + c) 0

theorem EV_pk (B : Int) (f : List Int) : ∀ N, f.length ≤ N → EV B (gd f) N = pk B f := by
  induction f with
  | nil =>
    intro N _
    have : gd [] = fun _ => 0 := by funext k; exact gd_nil k
    rw [this, EV_zero]; rfl
  | cons c f ih =>
    intro N hN
    cases N with
    | zero => simp at hN
    | succ N =>
      have : (fun k => gd (c :: f) (k + 1)) = gd f := by funext k; exact gd_succ c f k
      simp only [EV, this, gd_zero]
      rw [ih N (by simpa using hN)]
      show c + B * pk B f = pk B f * B + c
      rw [Int.mul_comm, Int.add_comm]

theorem EV_co (B : Int) (g : List Int) (f : List Int) : ∀ N, f.length + g.length ≤ N → EV B (co f (gd g)) N = pk B f * pk B g := by
  induction f with
  | nil =>
    intro N _
    have : co [] (gd g) = fun _ => 0 := by funext k; rfl
    rw [this, EV_zero]
    show 0 = 0 * _
    rw [Int.zero_mul]
  | cons c f ih =>
    intro N hN
    cases N with
    | zero => simp at hN
    | succ N =>
      simp only [List.length_cons] at hN
      have e : (fun k => co (c :: f) (gd g) (k + 1)) = fun k => co f (gd g) k + c * gd g (k + 1) := by
        funext k
        show c * gd g (k + 1) + co f (gd g) k = _
        rw [Int.add_comm]
      have hg := EV_pk B g (N + 1) (by omega)
      simp only [EV] at hg
      simp only [EV]
      rw [e, EV_add, ih N (by omega), ← hg]
      show c * gd g 0 + 0 + _ = (pk B f * B + c) * _
      simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
      omega

theorem shl_ok (a s : Int) (hs : 0 ≤ s) : pyShl a s = .ok (a * 2 ^ s.toNat) := by
  have : ¬ s < 0 := by omega
  simp [pyShl, this]

theorem shr_ok (a s : Int) (hs : 0 ≤ s) : pyShr a s = .ok (Int.fdiv a (2 ^ s.toNat)) := by
  have : ¬ s < 0 := by omega
  simp [pyShr, this]

theorem two_pow_pos (n : Nat) : (0 : Int) < 2 ^ n := Int.pow_pos (by omega)

theorem pack_run (s : Int) (hs : 0 ≤ s) (f : List Int) :
    List.foldlM (m := Res) (fun a c => pyShl a s >>= fun u => .ok (u + c)) 0 f.reverse = .ok (pk (2 ^ s.toNat) f) := by
  simp only [shl_ok _ s hs, ok_bind]
  rw [foldlM_ok, List.foldl_reverse]
  rfl

theorem div_step (B a X : Int) (h0 : 0 ≤ a) (h1 : a < B) : Int.fdiv (a + B * X) B = X := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega), Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt h0 h1, Int.zero_add]

theorem EV_step (B : Int) (h : Nat → Int) (N k : Nat) (hk : k < N) :
    EV B (fun j => h (j + k)) (N - k) = h k + B * EV B (fun j => h (j + (k + 1))) (N - (k + 1)) := by
  have e : N - k = (N - (k + 1)) + 1 := by omega
  rw [e]
  simp only [EV, Nat.zero_add]
  have : (fun j => h (j + 1 + k)) = fun j => h (j + (k + 1)) := by funext j; congr 1; omega
  rw [this]

theorem unpack_run (s p : Int) (hs : 0 ≤ s) (hp : ¬ p = 0) (h : Nat → Int) (N n : Nat) (hn : n ≤ N)
    (hb : ∀ k, k < n → 0 ≤ h k ∧ h k < 2 ^ s.toNat) :
    ∃ a', List.foldlM (m := Res) (fun (st : List Int × Int) (_ : Int) =>
        pyShr st.2 s >>= fun c => pyShl c s >>= fun u => pyMod (st.2 - u) p >>= fun m => .ok (st.1 ++ [m], c))
      ([], EV (2 ^ s.toNat) h N) (pyRange 0 (n : Int)) = .ok ((List.range n).map (fun k => Int.fmod (h k) p), a') := by
  refine ⟨EV (2 ^ s.toNat) (fun j => h (j + n)) (N - n), ?_⟩
  have r := range_inv (fun (st : List Int × Int) (_ : Int) =>
        pyShr st.2 s >>= fun c => pyShl c s >>= fun u => pyMod (st.2 - u) p >>= fun m => (.ok (st.1 ++ [m], c) : Res (List Int × Int)))
      (fun k => ((List.range k).map (fun k => Int.fmod (h k) p), EV (2 ^ s.toNat) (fun j => h (j + k)) (N - k))) n (by
    intro k hk
    have b := hb k hk
    simp only [shr_ok _ s hs, shl_ok _ s hs, ok_bind, EV_step _ h N k (by omega), div_step _ _ _ b.1 b.2, pyMod, if_neg hp]
    have e : ∀ B X : Int, h k + B * X - X * B = h k := by intro B X; rw [Int.mul_comm B X]; omega
    rw [e, List.range_succ, List.map_append]
    rfl)
  exact r

theorem co_bound (Mf Mg : Int) (G : Nat → Int) (h0 : 0 ≤ Mf) (h1 : 0 ≤ Mg) (hG : ∀ k, 0 ≤ G k ∧ G k ≤ Mg) (f : List Int) :
    (∀ x ∈ f, 0 ≤ x ∧ x ≤ Mf) → ∀ k, 0 ≤ co f G k ∧ co f G k ≤ (f.length : Int) * (Mf * Mg) := by
  induction f with
  | nil => intro _ k; show 0 ≤ (0 : Int) ∧ (0 : Int) ≤ _; simp
  | cons c f ih =>
    intro hf k
    have hc := hf c (by simp)
    have a1 : 0 ≤ c * G k := Int.mul_nonneg hc.1 (hG k).1
    have a2 : c * G k ≤ Mf * Mg := Int.mul_le_mul hc.2 (hG k).2 (hG k).1 h0
    have a3 : 0 ≤ Mf * Mg := Int.mul_nonneg h0 h1
    have a4 : 0 ≤ (f.length : Int) * (Mf * Mg) := Int.mul_nonneg (by omega) a3
    have e : ((c :: f).length : Int) * (Mf * Mg) = (f.length : Int) * (Mf * Mg) + Mf * Mg := by
      rw [List.length_cons, Int.natCast_succ, Int.add_mul, Int.one_mul]
    rw [e]
    cases k with
    | zero => show 0 ≤ c * G 0 + 0 ∧ c * G 0 + 0 ≤ _; omega
    | succ k =>
      have := ih (fun x hx => hf x (by simp [hx])) k
      show 0 ≤ c * G (k + 1) + co f G k ∧ c * G (k + 1) + co f G k ≤ _
      omega

theorem inner_mul (f g : List Int) (i : Nat) (hf : 0 < f.length) (hg : 0 < g.length) (hi : i < f.length + g.length - 1) :
    List.foldlM (m := Res) (fun s j => pyGet f j >>= fun a => pyGet g ((i : Int) - j) >>= fun b => .ok (s + a * b)) 0
      (pyRange (max 0 ((i : Int) - (len g - 1))) (min (i : Int) (len f - 1) + 1)) = .ok (co f (gd g) i) := by
  have lf : len f = (f.length : Int) := rfl
  have lg : len g = (g.length : Int) := rfl
  rw [lf, lg]
  rw [foldlM_congr (g := fun s j => .ok (s + gd f j.toNat * gd g ((i : Int) - j).toNat)) _ _ (by
    intro s j hj
    have hj := mem_range _ _ _ hj
    rw [get_gd f j (by omega) (by omega), get_gd g _ (by omega) (by omega)]; rfl)]
  rw [foldlM_ok, fold_SS (fun k => gd f k * gd g (i - k)) (fun j => gd f j.toNat * gd g ((i : Int) - j).toNat) _ _ _ (by omega) (by omega)
    (by intro k; have : ((i : Int) - (k : Int)).toNat = i - k := by omega
        simp only [this, Int.toNat_natCast])]
  rw [← co_SS]
  have z : SS (fun k => gd f k * gd g (i - k)) (max 0 ((i : Int) - ((g.length : Int) - 1))).toNat = 0 := by
    apply SS_zero
    intro k hk
    rw [gd_out g (i - k) (by omega), Int.mul_zero]
  have t : SS (fun k => gd f k * gd g (i - k)) (i + 1) = SS (fun k => gd f k * gd g (i - k)) (min (i : Int) ((f.length : Int) - 1) + 1).toNat := by
    have e : i + 1 = (min (i : Int) ((f.length : Int) - 1) + 1).toNat + (i + 1 - (min (i : Int) ((f.length : Int) - 1) + 1).toNat) := by omega
    rw [e]
    apply SS_tail
    intro k h1 h2
    rw [gd_out f k (by omega), Int.zero_mul]
  rw [z, t]
  congr 1
  omega

open Prog in
theorem old_mul {F : Type} [Flt F] (E : Ext F) (f g : List Int) (p : Int) (K : Unit) (hf : 0 < f.length) (hg : 0 < g.length) (hp : ¬ p = 0) :
    Old.gf_mul E f g p K = Shared.gf_strip E ((List.range (f.length + g.length - 1)).map (fun k => Int.fmod (co f (gd g) k) p)) := by
  have lf : len f = (f.length : Int) := rfl
  have lg : len g = (g.length : Int) := rfl
  unfold Old.gf_mul Shared.gf_degree
  simp only [pure_eq_ok, bind_ok_right]
  have e : len f - 1 + (len g - 1) + 1 = ((f.length + g.length - 1 : Nat) : Int) := by omega
  have r : List.replicate (((f.length + g.length - 1 : Nat) : Int)).toNat (0 : Int) =
      (fun n => (List.range (f.length + g.length - 1)).map (fun k => if k < n then Int.fmod (co f (gd g) k) p else 0)) 0 := by
    apply List.ext_getElem <;> simp
  rw [e, r, range_inv _ (fun n => (List.range (f.length + g.length - 1)).map (fun k => if k < n then Int.fmod (co f (gd g) k) p else 0))]
  · rw [ok_bind]
    congr 1
    apply List.map_congr_left
    intro j hj
    rw [if_pos (List.mem_range.mp hj)]
  · intro k hk
    rw [inner_mul f g k hf hg hk, ok_bind, modify_in _ _ _ (by omega) (by simp; omega)]
    simp only [pyMod, if_neg hp, ok_bind, Int.toNat_natCast, set_map]
    congr 1
    apply List.map_congr_left
    intro j _
    by_cases h1 : j = k
    · subst h1; simp
    · by_cases h2 : j < k
      · have : j < k + 1 := by omega
        simp [h1, h2, this]
      · have : ¬ j < k + 1 := by omega
        simp [h1, h2, this]

open Prog in
theorem old_mul_zero {F : Type} [Flt F] (E : Ext F) (f g : List Int) (K : Unit) (hf : 0 < f.length) (hg : 0 < g.length) :
    Old.gf_mul E f g 0 K = .error .zeroDiv := by
  have lf : len f = (f.length : Int) := rfl
  have lg : len g = (g.length : Int) := rfl
  unfold Old.gf_mul Shared.gf_degree
  simp only [pure_eq_ok, bind_ok_right]
  rw [range_err (e := .zeroDiv) (hN := by omega)]
  · rfl
  · have := inner_mul f g 0 hf hg (by omega)
    simp only [Int.natCast_zero] at this
    rw [this, ok_bind, modify_in _ _ _ (by omega) (by simp; omega)]
    simp [pyMod]

open Prog in
theorem packed {F : Type} [Flt F] (E : Ext F) (f g : List Int) (p s Mf Mg : Int) (K : Unit) (hf : 0 < f.length) (hg : 0 < g.length)
    (hs : 0 ≤ s) (h0 : 0 ≤ Mf) (h1 : 0 ≤ Mg) (bf : ∀ x ∈ f, 0 ≤ x ∧ x ≤ Mf) (bg : ∀ x ∈ g, 0 ≤ x ∧ x ≤ Mg)
    (hB : len f * Mf * Mg < 2 ^ s.toNat) : New._gf_mul_packed E f g s p = Old.gf_mul E f g p K := by
  have lf : len f = (f.length : Int) := rfl
  have lg : len g = (g.length : Int) := rfl
  unfold New._gf_mul_packed
  simp only [pure_eq_ok, bind_ok_right]
  rw [pack_run s hs f, ok_bind, pack_run s hs g, ok_bind]
  by_cases hp : p = 0
  · subst hp
    rw [old_mul_zero E f g K hf hg, range_err (e := .zeroDiv) (hN := by omega)]
    · rfl
    · simp [shr_ok _ s hs, shl_ok _ s hs, pyMod]
  · rw [old_mul E f g p K hf hg hp, ← EV_co _ g f (f.length + g.length) (Nat.le_refl _)]
    have e : len f + len g - 1 = ((f.length + g.length - 1 : Nat) : Int) := by omega
    obtain ⟨a', ha⟩ := unpack_run s p hs hp (co f (gd g)) (f.length + g.length) (f.length + g.length - 1) (by omega) (by
      intro k _
      have := co_bound Mf Mg (gd g) h0 h1 (gd_bound g Mg h1 bg) f bf k
      rw [lf, Int.mul_assoc] at hB
      omega)
    rw [e, ha, ok_bind]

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

open Prog in
theorem sub_eq {F : Type} [Flt F] (E : Ext F) (f g : List Int) (p : Int) (K : Unit) : New._gf_sub E f g p K = Old.gf_sub E f g p K := by
  unfold New._gf_sub Old.gf_sub
  simp only [Old.gf_neg, Shared.gf_degree, pure_eq_ok, ok_bind, bind_ok_right]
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

theorem co2 (a b : Int) (f : List Int) : ∀ k, co f (gd [a, b]) k = gd f k * a + (match k with | 0 => 0 | j + 1 => gd f j * b) := by
  induction f with
  | nil => intro k; cases k <;> simp [co, gd_nil]
  | cons c f ih =>
    intro k
    cases k with
    | zero => simp [co, gd_zero]
    | succ k =>
      show c * gd [a, b] (k + 1) + co f (gd [a, b]) k = gd (c :: f) (k + 1) * a + gd (c :: f) k * b
      rw [ih k, gd_succ]
      cases k with
      | zero => simp [gd_zero, gd_succ]; omega
      | succ k => simp [gd_succ, gd_nil]

theorem co1 (c : Int) (G : Nat → Int) (k : Nat) : co [c] G k = c * G k := by
  cases k <;> simp [co]

open Prog in
theorem short2 {F : Type} [Flt F] (E : Ext F) (f g : List Int) (p : Int) (K : Unit) (hg : len g = 2) (hf : 1 ≤ len f) :
    (pyGet g 0 >>= fun a => pyGet g 1 >>= fun b => pyGet f 0 >>= fun x => pyMod (x * a) p >>= fun y =>
      List.mapM (m := Res) (fun i => pyGet f i >>= fun u => pyGet f (i - 1) >>= fun v => pyMod (u * a + v * b) p) (pyRange 1 (len f)) >>= fun l =>
      pyGet f (len f - 1) >>= fun z => pyMod (z * b) p >>= fun w => Shared.gf_strip E ([y] ++ l ++ [w])) = Old.gf_mul E f g p K := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, g = [a, b] := by
    match g, hg with
    | [a, b], _ => exact ⟨a, b, rfl⟩
    | [], h => simp at h
    | [a], h => simp at h
    | a :: b :: c :: t, h => have := len_nonneg t; simp at h; omega
  have lf : len f = (f.length : Int) := rfl
  obtain ⟨N, hN⟩ : ∃ N, f.length = N + 1 := ⟨f.length - 1, by omega⟩
  have g0 : pyGet [a, b] 0 = .ok a := rfl
  have g1 : pyGet [a, b] 1 = .ok b := rfl
  rw [g0, ok_bind, g1, ok_bind, get_gd f 0 (by omega) (by simp; omega), ok_bind]
  by_cases hp : p = 0
  · subst hp
    rw [old_mul_zero E f [a, b] K (by omega) (by simp)]
    simp [pyMod]
  · rw [old_mul E f [a, b] p K (by omega) (by simp) hp]
    rw [mapM_congr (g := fun i => .ok (Int.fmod (gd f i.toNat * a + gd f (i - 1).toNat * b) p)) _ (by
      intro i hi
      have hi := mem_range _ _ _ hi
      rw [get_gd f i (by omega) (by omega), ok_bind, get_gd f (i - 1) (by omega) (by omega), ok_bind, pyMod, if_neg hp])]
    rw [mapM_oks, get_gd f (len f - 1) (by omega) (by omega)]
    simp only [pyMod, if_neg hp, ok_bind, co2]
    congr 1
    have e : f.length + [a, b].length - 1 = N + 1 + 1 := by simp; omega
    rw [e, List.range_succ_eq_map, List.range_succ, lf, hN]
    have e2 : (((N + 1 : Nat) : Int) - 1).toNat = N := by omega
    simp only [e2, pyRange, List.map_append, List.map_cons, List.map_nil, List.map_map, List.cons_append, List.nil_append]
    rw [gd_out f (N + 1) (by omega)]
    have e3 : ∀ x y : Int, 0 * x + y = y := by intro x y; rw [Int.zero_mul, Int.zero_add]
    rw [e3]
    congr 1
    · simp
    · congr 1
      apply List.map_congr_left
      intro k _
      have k1 : (1 + (k : Int)).toNat = k + 1 := by omega
      have k2 : (1 + (k : Int) - 1).toNat = k := by omega
      simp only [Function.comp, k1, k2]

open Prog in
theorem short1 {F : Type} [Flt F] (E : Ext F) (f g : List Int) (p : Int) (K : Unit) (hf : len f = 1) :
    (pyGet f 0 >>= fun a => List.mapM (m := Res) (fun c => pyMod (a * c) p) g >>= fun l => Shared.gf_strip E l) = Old.gf_mul E f g p K := by
  obtain ⟨a, rfl⟩ : ∃ a, f = [a] := by
    match f, hf with
    | [a], _ => exact ⟨a, rfl⟩
    | [], h => simp at h
    | a :: b :: t, h => have := len_nonneg t; simp at h; omega
  have f0 : pyGet [a] 0 = .ok a := rfl
  rw [f0, ok_bind]
  cases g with
  | nil =>
    unfold Old.gf_mul Shared.gf_degree
    simp [pyRange, mapM_nil']
  | cons c g =>
    by_cases hp : p = 0
    · subst hp
      rw [old_mul_zero E [a] (c :: g) K (by simp) (by simp), mapM_cons']
      simp [pyMod]
    · rw [old_mul E [a] (c :: g) p K (by simp) (by simp) hp]
      simp only [pyMod, if_neg hp]
      rw [mapM_oks, ok_bind]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range, co1]
        rw [gd_in (c :: g) i (by simpa using h1)]

open Prog in
theorem mul_eq {F : Type} [Flt F] (E : Ext F) (f g : List Int) (p : Int) (K : Unit) : New._gf_mul E f g p K = Old.gf_mul E f g p K := by
  have plain : New._gf_mul_plain E f g p K = Old.gf_mul E f g p K := rfl
  have lf : len f = (f.length : Int) := rfl
  have lg : len g = (g.length : Int) := rfl
  unfold New._gf_mul
  simp only [pure_eq_ok, bind_ok_right, plain]
  by_cases c2 : len g = 2 ∧ 1 ≤ len f
  · rw [if_pos c2]; exact short2 E f g p K c2.1 c2.2
  rw [if_neg c2]
  by_cases c1 : len f = 1
  · rw [if_pos c1]; exact short1 E f g p K c1
  rw [if_neg c1]
  by_cases h4 : 4 ≤ len f
  · by_cases h5 : 4 ≤ len g
    · by_cases h30 : 30 ≤ len f * len g
      · have nf : f ≠ [] := by intro h; subst h; simp at h4
        have ng : g ≠ [] := by intro h; subst h; simp at h5
        obtain ⟨mf, emf⟩ := min_ok f nf
        obtain ⟨mg, emg⟩ := min_ok g ng
        obtain ⟨Mf, eMf⟩ := max_ok f nf
        obtain ⟨Mg, eMg⟩ := max_ok g ng
        by_cases h0 : 0 ≤ mf
        · by_cases h1 : 0 ≤ mg
          · have bf : ∀ x ∈ f, 0 ≤ x ∧ x ≤ Mf := fun x hx => ⟨by have := min_le' f mf emf x hx; omega, max_ge f Mf eMf x hx⟩
            have bg : ∀ x ∈ g, 0 ≤ x ∧ x ≤ Mg := fun x hx => ⟨by have := min_le' g mg emg x hx; omega, max_ge g Mg eMg x hx⟩
            have hMf : 0 ≤ Mf := by obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil f nf; have := bf x hx; omega
            have hMg : 0 ≤ Mg := by obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil g ng; have := bg x hx; omega
            have P := fun s hs hB => packed E f g p s Mf Mg K (by omega) (by omega) hs hMf hMg bf bg hB
            simp only [h4, h5, h30, if_true, emf, emg, eMf, eMg, ok_bind, h0, h1, decide_true]
            by_cases b1 : len f * Mf * Mg < 65536
            · rw [if_pos b1]; exact P 16 (by decide) (Int.lt_of_lt_of_le b1 (by decide))
            rw [if_neg b1]
            by_cases b2 : len f * Mf * Mg < 16777216
            · rw [if_pos b2]; exact P 24 (by decide) (Int.lt_of_lt_of_le b2 (by decide))
            rw [if_neg b2]
            by_cases b3 : len f * Mf * Mg < 4294967296
            · rw [if_pos b3]; exact P 32 (by decide) (Int.lt_of_lt_of_le b3 (by decide))
            rw [if_neg b3]
            by_cases b4 : len f * Mf * Mg < 281474976710656
            · rw [if_pos b4]; exact P 48 (by decide) (Int.lt_of_lt_of_le b4 (by decide))
            rw [if_neg b4]
            by_cases b5 : len f * Mf * Mg < 18446744073709551616
            · rw [if_pos b5]; exact P 64 (by decide) (Int.lt_of_lt_of_le b5 (by decide))
            rw [if_neg b5]
            by_cases b6 : 8 ≤ len f ∧ (8 ≤ len g ∧ len f * Mf * Mg < 340282366920938463463374607431768211456)
            · rw [if_pos b6]; exact P 128 (by decide) (Int.lt_of_lt_of_le b6.2.2 (by decide))
            rw [if_neg b6]
          · simp [h4, h5, h30, emf, emg, h0, h1]
        · simp [h4, h5, h30, emf, h0]
      · simp [h4, h5, h30]
    · simp [h4, h5]
  · simp [h4]

theorem main : Prog.Statement := by
  intro F _ E f g h p K
  unfold New.gf_sub_mul Old.gf_sub_mul
  simp only [mul_eq, sub_eq]
