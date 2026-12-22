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

theorem gd_map (c : Nat → Int) (N k : Nat) (h : k < N) : gd ((List.range N).map c) k = c k := by
  rw [gd_in _ _ (by simpa using h)]; simp

theorem map_gd (f : List Int) : (List.range f.length).map (gd f) = f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact gd_in f i h2

theorem fold_sub (H : Nat → Int) (h : Int → Int) (lo hi off s : Int) (h0 : 0 ≤ lo + off) (h1 : lo ≤ hi) (e : ∀ k : Nat, h ((k : Int) - off) = H k) :
    (pyRange lo hi).foldl (fun s j => s - h j) s = s - (SS H (hi + off).toNat - SS H (lo + off).toNat) := by
  have key : ∀ n : Nat, (List.range n).foldl (fun s (k : Nat) => s - h (lo + (k : Int))) s = s - (SS H ((lo + off).toNat + n) - SS H (lo + off).toNat) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, ih]
      have : lo + (n : Int) = (((lo + off).toNat + n : Nat) : Int) - off := by omega
      simp only [List.foldl_cons, List.foldl_nil]
      rw [this, e]
      show _ = s - ((SS H ((lo + off).toNat + n) + H ((lo + off).toNat + n)) - SS H (lo + off).toNat)
      omega
  rw [pyRange, List.foldl_map, key]
  have : (lo + off).toNat + (hi - lo).toNat = (hi + off).toNat := by omega
  rw [this]

theorem inner_div (c : Nat → Int) (g : List Int) (N dg n i : Nat) (hg : g.length = dg + 1) (hN : N = n + dg) (hn : 1 ≤ n) (hi : i < N) (s : Int) :
    List.foldlM (m := Res) (fun s j => pyGet ((List.range N).map c) ((i : Int) + j - (dg : Int)) >>= fun a => pyGet g ((dg : Int) - j) >>= fun b => .ok (s - a * b)) s
      (pyRange (max 0 ((dg : Int) - (i : Int))) (min ((N : Int) - 1 - (i : Int)) ((dg : Int) - 1) + 1)) =
    .ok (s - SS (fun t => c t * gd g (i - t)) (min i n)) := by
  rw [foldlM_congr (g := fun s j => .ok (s - c ((i : Int) + j - (dg : Int)).toNat * gd g ((dg : Int) - j).toNat)) _ _ (by
    intro s j hj
    have hj := mem_range _ _ _ hj
    rw [get_gd _ ((i : Int) + j - (dg : Int)) (by omega) (by simp; omega), get_gd g _ (by omega) (by omega), gd_map _ _ _ (by omega)]; rfl)]
  rw [foldlM_ok, fold_sub (fun t => c t * gd g (i - t)) (fun j => c ((i : Int) + j - (dg : Int)).toNat * gd g ((dg : Int) - j).toNat) _ _ ((i : Int) - dg) _
    (by omega) (by omega)
    (by intro k
        have a1 : ((i : Int) + ((k : Int) - ((i : Int) - dg)) - (dg : Int)).toNat = k := by omega
        have a2 : ((dg : Int) - ((k : Int) - ((i : Int) - dg))).toNat = i - k := by omega
        simp only [a1, a2])]
  have z : SS (fun t => c t * gd g (i - t)) (max 0 ((dg : Int) - (i : Int)) + ((i : Int) - dg)).toNat = 0 := by
    apply SS_zero
    intro k hk
    rw [gd_out g (i - k) (by omega), Int.mul_zero]
  have t : (min ((N : Int) - 1 - (i : Int)) ((dg : Int) - 1) + 1 + ((i : Int) - dg)).toNat = min i n := by omega
  rw [z, t]
  congr 2
  omega

/-- The coefficients that division stores one after the other. -/
def RL (F G : Nat → Int) (inv p : Int) (n : Nat) : Nat → Nat → Int
  | 0 => F
  | k + 1 => fun x => if x = k then
      Int.fmod (if k < n then (F k - SS (fun t => RL F G inv p n k t * G (k - t)) (min k n)) * inv
        else F k - SS (fun t => RL F G inv p n k t * G (k - t)) (min k n)) p
      else RL F G inv p n k x

theorem RL_ge (F G : Nat → Int) (inv p : Int) (n : Nat) : ∀ k x, k ≤ x → RL F G inv p n k x = F x := by
  intro k
  induction k with
  | zero => intro x _; rfl
  | succ k ih =>
    intro x hx
    have : ¬ x = k := by omega
    simp only [RL, if_neg this]
    exact ih x (by omega)

theorem RL_lt (F G : Nat → Int) (inv p : Int) (n : Nat) (x : Nat) : ∀ k, x < k → RL F G inv p n k x = RL F G inv p n (x + 1) x := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro hx
    by_cases h : x = k
    · rw [h]
    · have : RL F G inv p n (k + 1) x = RL F G inv p n k x := by simp only [RL, if_neg h]
      rw [this, ih (by omega)]

theorem RL_at (F G : Nat → Int) (inv p : Int) (n k : Nat) : RL F G inv p n (k + 1) k =
    Int.fmod (if k < n then (F k - SS (fun t => RL F G inv p n (t + 1) t * G (k - t)) (min k n)) * inv
        else F k - SS (fun t => RL F G inv p n (t + 1) t * G (k - t)) (min k n)) p := by
  have e : SS (fun t => RL F G inv p n k t * G (k - t)) (min k n) = SS (fun t => RL F G inv p n (t + 1) t * G (k - t)) (min k n) := by
    apply SS_congr
    intro t ht
    rw [RL_lt F G inv p n t k (by omega)]
  rw [← e]
  simp only [RL, if_true]

open Prog in
theorem old_div {F : Type} [Flt F] (E : Ext F) (f g : List Int) (p inv : Int) (K : Unit) (n dg : Nat) (hg : g.length = dg + 1) (hf : f.length = n + dg)
    (hn : 1 ≤ n) (hp : ¬ p = 0) (hi : E.ring_invert (gd g 0) p = .ok inv) :
    ∃ r : Nat → Int, (∀ k, k < n → r k = Int.fmod ((gd f k - SS (fun t => r t * gd g (k - t)) k) * inv) p) ∧
      (Shared.gf_div E f g p K >>= fun u => .ok u.2) =
        Shared.gf_strip E ((List.range dg).map (fun j => Int.fmod (gd f (n + j) - SS (fun t => r t * gd g (n + j - t)) n) p)) := by
  refine ⟨fun k => RL (gd f) (gd g) inv p n (k + 1) k, ?_, ?_⟩
  · intro k hk
    show RL (gd f) (gd g) inv p n (k + 1) k = Int.fmod ((gd f k - SS (fun t => RL (gd f) (gd g) inv p n (t + 1) t * gd g (k - t)) k) * inv) p
    rw [RL_at, if_pos hk, Nat.min_eq_left (by omega)]
  · have lf : len f = (f.length : Int) := rfl
    have lg : len g = (g.length : Int) := rfl
    have a1 : len g - 1 = (dg : Int) := by omega
    have a2 : len f - 1 = ((n + dg : Nat) : Int) - 1 := by omega
    have a3 : ¬ len g = 0 := by omega
    have a4 : ¬ ((n + dg : Nat) : Int) - 1 < (dg : Int) := by omega
    have a5 : ((n + dg : Nat) : Int) - 1 + 1 = ((n + dg : Nat) : Int) := by omega
    have a6 : ((n + dg : Nat) : Int) - 1 - (dg : Int) + 1 = (n : Int) := by omega
    unfold Shared.gf_div Shared.gf_degree
    simp only [pure_eq_ok, bind_ok_right, a1, a2, a3, a4, a5, a6, not_true_eq_false, not_false_eq_true, if_true, if_false]
    rw [get_gd g 0 (by omega) (by simp; omega)]
    simp only [ok_bind, Int.toNat_zero, hi]
    have e0 : f = (fun k => (List.range (n + dg)).map (RL (gd f) (gd g) inv p n k)) 0 := by
      show f = (List.range (n + dg)).map (gd f)
      rw [← hf, map_gd]
    generalize hF : gd f = FF at e0 ⊢
    rw [e0, range_inv _ (fun k => (List.range (n + dg)).map (RL FF (gd g) inv p n k)) (n + dg)]
    · rw [ok_bind, slice_from _ _ (by omega)]
      have d : List.drop (n : Int).toNat ((List.range (n + dg)).map (RL FF (gd g) inv p n (n + dg))) =
          (List.range dg).map (fun j => Int.fmod (FF (n + j) - SS (fun t => RL FF (gd g) inv p n (t + 1) t * gd g (n + j - t)) n) p) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          have hi : i < dg := by simpa using h2
          simp only [List.getElem_drop, List.getElem_map, List.getElem_range, Int.toNat_natCast]
          rw [RL_lt _ _ _ _ _ (n + i) (n + dg) (by omega), RL_at, if_neg (by omega), Nat.min_eq_right (by omega)]
      rw [d]
      generalize Shared.gf_strip E _ = z
      cases z <;> rfl
    · intro k hk
      rw [get_gd _ (k : Int) (by omega) (by simp; omega), ok_bind, Int.toNat_natCast, gd_map _ _ _ hk,
        inner_div _ g (n + dg) dg n k hg rfl hn hk, ok_bind, modify_in _ _ _ (by omega) (by simp; omega)]
      simp only [pyMod, if_neg hp, ok_bind, Int.toNat_natCast, set_map]
      congr 1
      apply List.map_congr_left
      intro j _
      have q : ((k : Int) ≤ ((n + dg : Nat) : Int) - 1 - (dg : Int)) = (k < n) := propext (by omega)
      simp only [RL, RL_ge _ _ _ _ _ k k (Nat.le_refl k), q]

open Prog in
theorem old_div_inv {F : Type} [Flt F] (E : Ext F) (f g : List Int) (p : Int) (e : Err) (K : Unit) (n dg : Nat) (hg : g.length = dg + 1) (hf : f.length = n + dg)
    (hn : 1 ≤ n) (hi : E.ring_invert (gd g 0) p = .error e) :
    (Shared.gf_div E f g p K >>= fun u => .ok u.2) = (.error e : Res (List Int)) := by
  have lf : len f = (f.length : Int) := rfl
  have lg : len g = (g.length : Int) := rfl
  have a3 : ¬ len g = 0 := by omega
  have a4 : ¬ len f - 1 < len g - 1 := by omega
  unfold Shared.gf_div Shared.gf_degree
  simp only [pure_eq_ok, bind_ok_right, a3, a4, not_true_eq_false, not_false_eq_true, if_true, if_false]
  rw [get_gd g 0 (by omega) (by simp; omega)]
  simp only [ok_bind, Int.toNat_zero, hi, error_bind]

open Prog in
theorem old_div_zero {F : Type} [Flt F] (E : Ext F) (f g : List Int) (inv : Int) (K : Unit) (n dg : Nat) (hg : g.length = dg + 1) (hf : f.length = n + dg)
    (hn : 1 ≤ n) (hi : E.ring_invert (gd g 0) 0 = .ok inv) :
    (Shared.gf_div E f g 0 K >>= fun u => .ok u.2) = (.error .zeroDiv : Res (List Int)) := by
  have lf : len f = (f.length : Int) := rfl
  have lg : len g = (g.length : Int) := rfl
  have a1 : len g - 1 = (dg : Int) := by omega
  have a2 : len f - 1 = ((n + dg : Nat) : Int) - 1 := by omega
  have a3 : ¬ len g = 0 := by omega
  have a4 : ¬ ((n + dg : Nat) : Int) - 1 < (dg : Int) := by omega
  unfold Shared.gf_div Shared.gf_degree
  simp only [pure_eq_ok, bind_ok_right, a1, a2, a3, a4, not_true_eq_false, not_false_eq_true, if_true, if_false]
  rw [get_gd g 0 (by omega) (by simp; omega)]
  simp only [ok_bind, Int.toNat_zero, hi]
  have e0 : f = (List.range (n + dg)).map (gd f) := by rw [← hf, map_gd]
  generalize gd f = FF at e0
  rw [e0, range_err (e := .zeroDiv) (hN := by omega)]
  · rfl
  · have q := inner_div FF g (n + dg) dg n 0 hg rfl hn (by omega) (FF 0)
    simp only [Int.natCast_zero] at q
    rw [get_gd _ 0 (by omega) (by simp; omega), ok_bind, Int.toNat_zero, gd_map _ _ _ (by omega), q, ok_bind,
      modify_in _ _ _ (by omega) (by simp; omega)]
    simp [pyMod]

/-! ### Congruence modulo p -/

def Cong (p x y : Int) : Prop := ∃ e, x = y + p * e

theorem Cong.rfl' (p x : Int) : Cong p x x := ⟨0, by simp⟩

theorem Cong.add {p x y u v : Int} (h : Cong p x y) (k : Cong p u v) : Cong p (x + u) (y + v) := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := k
  exact ⟨a + b, by rw [Int.mul_add]; omega⟩

theorem Cong.mul {p x y u v : Int} (h : Cong p x y) (k : Cong p u v) : Cong p (x * u) (y * v) := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := k
  refine ⟨a * v + y * b + p * (a * b), ?_⟩
  simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem Cong.fmod (p x : Int) : Cong p (Int.fmod x p) x := ⟨-(Int.fdiv x p), by rw [Int.fmod_def, Int.mul_neg]; omega⟩

theorem Cong.symm {p x y : Int} (h : Cong p x y) : Cong p y x := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨-a, by rw [Int.mul_neg]; omega⟩

theorem Cong.trans {p x y z : Int} (h : Cong p x y) (k : Cong p y z) : Cong p x z := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := k
  exact ⟨a + b, by rw [Int.mul_add]; omega⟩

theorem Cong.eq {p x y : Int} (h : Cong p x y) : Int.fmod x p = Int.fmod y p := by
  obtain ⟨a, rfl⟩ := h
  exact Int.add_mul_fmod_self_left _ _ _

/-- The fields of the packed remainder. -/
def WW (G : Nat → Int) (neg p : Int) (F : Nat → Int) : Nat → Nat → Int
  | 0 => F
  | i + 1 => fun j => WW G neg p F i (j + 1) + Int.fmod (WW G neg p F i 0 * neg) p * G (j + 1)

theorem WW_bound (G : Nat → Int) (neg p : Int) (F : Nat → Int) (Mf Mg : Int) (hp : 0 < p) (h1 : 0 ≤ Mg)
    (hF : ∀ k, 0 ≤ F k ∧ F k ≤ Mf) (hG : ∀ k, 0 ≤ G k ∧ G k ≤ Mg) : ∀ i j, 0 ≤ WW G neg p F i j ∧ WW G neg p F i j ≤ Mf + (i : Int) * (p * Mg) := by
  intro i
  induction i with
  | zero => intro j; have := hF j; simp only [WW]; simp; exact this
  | succ i ih =>
    intro j
    have a := ih (j + 1)
    have b0 := Int.fmod_nonneg_of_pos (WW G neg p F i 0 * neg) hp
    have b1 := Int.fmod_lt_of_pos (WW G neg p F i 0 * neg) hp
    have c0 := Int.mul_nonneg b0 (hG (j + 1)).1
    have c1 : Int.fmod (WW G neg p F i 0 * neg) p * G (j + 1) ≤ p * Mg := Int.mul_le_mul (Int.le_of_lt b1) (hG (j + 1)).2 (hG (j + 1)).1 (Int.le_of_lt hp)
    have e : ((i + 1 : Nat) : Int) * (p * Mg) = (i : Int) * (p * Mg) + p * Mg := by rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
    rw [e]
    simp only [WW]
    omega

theorem WW_cong (F G r : Nat → Int) (neg inv p : Int) (n : Nat) (hneg : Cong p neg (-inv))
    (hr : ∀ k, k < n → r k = Int.fmod ((F k - SS (fun t => r t * G (k - t)) k) * inv) p) :
    ∀ i, i ≤ n → ∀ j, Cong p (WW G neg p F i j) (F (i + j) - SS (fun t => r t * G (i + j - t)) i) := by
  intro i
  induction i with
  | zero => intro _ j; simp only [WW, SS, Nat.zero_add, Int.sub_zero]; exact Cong.rfl' _ _
  | succ i ih =>
    intro hi j
    have a := ih (by omega) (j + 1)
    have b := ih (by omega) 0
    rw [Nat.add_zero] at b
    have c : Cong p (Int.fmod (WW G neg p F i 0 * neg) p) (-(r i)) := by
      refine (Cong.fmod _ _).trans ((b.mul hneg).trans ?_)
      rw [hr i (by omega)]
      have d := (Cong.fmod p ((F i - SS (fun t => r t * G (i - t)) i) * inv)).symm
      obtain ⟨e, he⟩ := d
      refine ⟨-e, ?_⟩
      rw [Int.mul_neg, Int.mul_neg]
      omega
    have d := a.add (c.mul (Cong.rfl' p (G (j + 1))))
    have e1 : i + (j + 1) = i + 1 + j := by omega
    have e2 : i + 1 + j - i = j + 1 := by omega
    rw [e1] at d
    simp only [WW, SS, e2]
    rw [Int.neg_mul] at d
    have e3 : ∀ x y z : Int, x - (y + z) = x - y + -z := by intro x y z; omega
    rw [e3]
    exact d

open Prog in
theorem rem_packed {F : Type} [Flt F] (E : Ext F) (f g : List Int) (p s Mf Mg : Int) (K : Unit) (n dg : Nat) (hg : g.length = dg + 1) (hf : f.length = n + dg)
    (hn : 1 ≤ n) (hp : 0 < p) (hs : 0 ≤ s) (h0 : 0 ≤ Mf) (h1 : 0 ≤ Mg) (bf : ∀ x ∈ f, 0 ≤ x ∧ x ≤ Mf) (bg : ∀ x ∈ g, 0 ≤ x ∧ x ≤ Mg)
    (hB : Mf + (n : Int) * p * Mg < 2 ^ s.toNat) :
    (pyGet g 0 >>= fun x => E.ring_invert x p >>= fun y => pyMod (-y) p >>= fun z => New._gf_rem_packed E f g z s p) =
      (Shared.gf_div E f g p K >>= fun u => .ok u.2) := by
  have lf : len f = (f.length : Int) := rfl
  have lg : len g = (g.length : Int) := rfl
  have hp' : ¬ p = 0 := by omega
  rw [get_gd g 0 (by omega) (by simp; omega), ok_bind, Int.toNat_zero]
  cases hi : E.ring_invert (gd g 0) p with
  | error e => rw [old_div_inv E f g p e K n dg hg hf hn hi]; rfl
  | ok inv =>
    obtain ⟨r, hr, O⟩ := old_div E f g p inv K n dg hg hf hn hp' hi
    rw [O, ok_bind, pyMod, if_neg hp', ok_bind]
    generalize hz : Int.fmod (-inv) p = neg
    have hneg : Cong p neg (-inv) := by rw [← hz]; exact Cong.fmod _ _
    unfold New._gf_rem_packed
    simp only [pure_eq_ok, bind_ok_right]
    rw [pack_run s hs f, ok_bind, pack_run s hs g, ok_bind]
    have wb := WW_bound (gd g) neg p (gd f) Mf Mg hp h1 (gd_bound f Mf h0 bf) (gd_bound g Mg h1 bg)
    have small : ∀ i, i ≤ n → Mf + (i : Int) * (p * Mg) < 2 ^ s.toNat := by
      intro i hin
      have : (i : Int) * (p * Mg) ≤ (n : Int) * (p * Mg) := Int.mul_le_mul_of_nonneg_right (by omega) (Int.mul_nonneg (by omega) h1)
      rw [Int.mul_assoc] at hB
      omega
    have e : len f - len g + 1 = (n : Int) := by omega
    have e' : len g - 1 = (dg : Int) := by omega
    have st0 : pk (2 ^ s.toNat) f = (fun i => EV (2 ^ s.toNat) (WW (gd g) neg p (gd f) i) (n + dg - i)) 0 := by
      show _ = EV _ (gd f) (n + dg - 0)
      rw [EV_pk _ f _ (by omega)]
    rw [e, e', st0, range_inv _ (fun i => EV (2 ^ s.toNat) (WW (gd g) neg p (gd f) i) (n + dg - i)) n]
    · rw [ok_bind]
      have e2 : n + dg - n = dg := by omega
      show _ = _
      rw [e2]
      obtain ⟨a', ha⟩ := unpack_run s p hs hp' (WW (gd g) neg p (gd f) n) dg dg (Nat.le_refl _) (by
        intro k _
        have := wb n k
        have := small n (Nat.le_refl _)
        omega)
      rw [ha, ok_bind]
      congr 1
      apply List.map_congr_left
      intro j _
      exact (WW_cong (gd f) (gd g) r neg inv p n hneg hr n (Nat.le_refl _) j).eq
    · intro i hin
      have e3 : n + dg - i = (n + dg - (i + 1)) + 1 := by omega
      have w0 := wb i 0
      have w1 := wb (i + 1) 0
      have s0 := small i (by omega)
      have s1 := small (i + 1) (by omega)
      have hW : pk (2 ^ s.toNat) g = EV (2 ^ s.toNat) (gd g) (n + dg - i) := (EV_pk _ g _ (by omega)).symm
      have b0 := Int.fmod_nonneg_of_pos (WW (gd g) neg p (gd f) i 0 * neg) hp
      have b1 := Int.fmod_lt_of_pos (WW (gd g) neg p (gd f) i 0 * neg) hp
      have g0 := gd_bound g Mg h1 bg 0
      have c0 := Int.mul_nonneg b0 g0.1
      have c1 : Int.fmod (WW (gd g) neg p (gd f) i 0 * neg) p * gd g 0 ≤ p * Mg := Int.mul_le_mul (Int.le_of_lt b1) g0.2 g0.1 (Int.le_of_lt hp)
      have e4 : ((i + 1 : Nat) : Int) * (p * Mg) = (i : Int) * (p * Mg) + p * Mg := by rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
      have s2 := small (i + 1) (by omega)
      rw [e4] at s2
      have hd : ∀ X : Int, WW (gd g) neg p (gd f) i 0 + 2 ^ s.toNat * X - X * 2 ^ s.toNat = WW (gd g) neg p (gd f) i 0 := by
        intro X; rw [Int.mul_comm (2 ^ s.toNat) X]; omega
      have hlow : ∀ X : Int, pyShr (WW (gd g) neg p (gd f) i 0 + 2 ^ s.toNat * X) s = .ok X := by
        intro X; rw [shr_ok _ s hs, div_step _ _ _ w0.1 (by omega)]
      have hE : EV (2 ^ s.toNat) (WW (gd g) neg p (gd f) i) (n + dg - i) =
          WW (gd g) neg p (gd f) i 0 + 2 ^ s.toNat * EV (2 ^ s.toNat) (fun k => WW (gd g) neg p (gd f) i (k + 1)) (n + dg - (i + 1)) := by
        rw [e3]; rfl
      have hsum := EV_add (2 ^ s.toNat) (Int.fmod (WW (gd g) neg p (gd f) i 0 * neg) p) (n + dg - i) (WW (gd g) neg p (gd f) i) (gd g)
      show _ = _
      rw [hE, hlow]
      simp only [ok_bind, shl_ok _ s hs, hd, pyMod, if_neg hp']
      rw [← hE, hW, ← hsum, e3]
      show pyShr (_ + _ * _ + 2 ^ s.toNat * _) s = _
      rw [shr_ok _ s hs, div_step _ _ _ (by omega) (by omega)]
      rfl

open Prog in
theorem rem_one {F : Type} [Flt F] (E : Ext F) (f g : List Int) (p : Int) (K : Unit) (dg : Nat) (hg : g.length = dg + 1) (hf : f.length = 1 + dg) :
    (pyGet f 0 >>= fun x => pyGet g 0 >>= fun y => E.ring_invert y p >>= fun z => pyMod (x * z) p >>= fun a =>
      List.mapM (m := Res) (fun i => pyGet f i >>= fun u => pyGet g i >>= fun v => pyMod (u - a * v) p) (pyRange 1 (len g - 1 + 1)) >>= fun l =>
      Shared.gf_strip E l) = (Shared.gf_div E f g p K >>= fun u => .ok u.2) := by
  have lg : len g = (g.length : Int) := rfl
  rw [get_gd f 0 (by omega) (by simp; omega), ok_bind, get_gd g 0 (by omega) (by simp; omega), ok_bind, Int.toNat_zero]
  cases hi : E.ring_invert (gd g 0) p with
  | error e => rw [old_div_inv E f g p e K 1 dg hg hf (by omega) hi]; rfl
  | ok inv =>
    rw [ok_bind]
    by_cases hp : p = 0
    · subst hp
      rw [old_div_zero E f g inv K 1 dg hg hf (by omega) hi]
      simp [pyMod]
    · obtain ⟨r, hr, O⟩ := old_div E f g p inv K 1 dg hg hf (by omega) hp hi
      rw [O, pyMod, if_neg hp, ok_bind]
      have r0 := hr 0 (by omega)
      simp only [SS, Int.sub_zero] at r0
      rw [← r0]
      rw [mapM_congr (g := fun i => .ok (Int.fmod (gd f i.toNat - r 0 * gd g i.toNat) p)) _ (by
        intro i hi
        have hi := mem_range _ _ _ hi
        rw [get_gd f i (by omega) (by omega), ok_bind, get_gd g i (by omega) (by omega), ok_bind, pyMod, if_neg hp])]
      rw [mapM_oks, ok_bind]
      have e : (len g - 1 + 1 - 1).toNat = dg := by omega
      rw [pyRange, e, List.map_map]
      congr 1
      apply List.map_congr_left
      intro j _
      have k1 : (1 + (j : Int)).toNat = 1 + j := by omega
      simp only [Function.comp, k1, SS, Int.zero_add, Nat.sub_zero]

open Prog in
theorem rem_two {F : Type} [Flt F] (E : Ext F) (f g : List Int) (p : Int) (K : Unit) (dg : Nat) (hd : 1 ≤ dg) (hg : g.length = dg + 1) (hf : f.length = 2 + dg) :
    (pyGet g 0 >>= fun y => E.ring_invert y p >>= fun z => pyGet f 0 >>= fun x => pyMod (x * z) p >>= fun a =>
      pyGet f 1 >>= fun x1 => pyGet g 1 >>= fun y1 => pyMod ((x1 - a * y1) * z) p >>= fun b =>
      List.mapM (m := Res) (fun i => pyGet f i >>= fun u => pyGet g i >>= fun v => pyGet g (i - 1) >>= fun w => pyMod (u - a * v - b * w) p) (pyRange 2 (len g - 1 + 1)) >>= fun l =>
      pyGet f (len g - 1 + 1) >>= fun x2 => pyGet g (len g - 1) >>= fun y2 => pyMod (x2 - b * y2) p >>= fun q =>
      Shared.gf_strip E (l ++ [q])) = (Shared.gf_div E f g p K >>= fun u => .ok u.2) := by
  have lg : len g = (g.length : Int) := rfl
  rw [get_gd g 0 (by omega) (by simp; omega), ok_bind, Int.toNat_zero]
  cases hi : E.ring_invert (gd g 0) p with
  | error e => rw [old_div_inv E f g p e K 2 dg hg hf (by omega) hi]; rfl
  | ok inv =>
    rw [ok_bind, get_gd f 0 (by omega) (by simp; omega), ok_bind, Int.toNat_zero]
    by_cases hp : p = 0
    · subst hp
      rw [old_div_zero E f g inv K 2 dg hg hf (by omega) hi]
      simp [pyMod]
    · obtain ⟨r, hr, O⟩ := old_div E f g p inv K 2 dg hg hf (by omega) hp hi
      have r0 := hr 0 (by omega)
      have r1 := hr 1 (by omega)
      simp only [SS, Int.sub_zero, Int.zero_add, Nat.sub_zero] at r0 r1
      have t1 : (1 : Int).toNat = 1 := rfl
      rw [O, pyMod, if_neg hp, ok_bind, ← r0, get_gd f 1 (by omega) (by simp; omega), ok_bind, get_gd g 1 (by omega) (by simp; omega), ok_bind,
        t1, pyMod, if_neg hp, ok_bind, ← r1]
      rw [mapM_congr (g := fun i => .ok (Int.fmod (gd f i.toNat - r 0 * gd g i.toNat - r 1 * gd g (i - 1).toNat) p)) _ (by
        intro i hi
        have hi := mem_range _ _ _ hi
        rw [get_gd f i (by omega) (by omega), ok_bind, get_gd g i (by omega) (by omega), ok_bind, get_gd g (i - 1) (by omega) (by omega), ok_bind, pyMod, if_neg hp])]
      rw [mapM_oks, ok_bind, get_gd f _ (by omega) (by omega), ok_bind, get_gd g _ (by omega) (by omega), ok_bind, pyMod, if_neg hp, ok_bind]
      obtain ⟨M, rfl⟩ : ∃ M, dg = M + 1 := ⟨dg - 1, by omega⟩
      have e : (len g - 1 + 1 - 2).toNat = M := by omega
      have e1 : (len g - 1 + 1).toNat = 2 + M := by omega
      have e2 : (len g - 1).toNat = M + 1 := by omega
      rw [pyRange, e, e1, e2, List.map_map, List.range_succ, List.map_append, List.map_cons, List.map_nil]
      congr 2
      · apply List.map_congr_left
        intro j _
        have k1 : (2 + (j : Int)).toNat = 2 + j := by omega
        have k2 : (2 + (j : Int) - 1).toNat = 2 + j - 1 := by omega
        simp only [Function.comp, k1, k2, SS, Int.zero_add, Nat.sub_zero]
        congr 1
        omega
      · have k3 : 2 + M - 1 = M + 1 := by omega
        simp only [SS, Int.zero_add, Nat.sub_zero, k3]
        rw [gd_out g (2 + M) (by omega), Int.mul_zero, Int.zero_add]

open Prog in
theorem rem_eq {F : Type} [Flt F] (E : Ext F) (f g : List Int) (p : Int) (K : Unit) :
    New._gf_rem E f g p K = (Shared.gf_div E f g p K >>= fun u => .ok u.2) := by
  unfold New._gf_rem
  have lf : len f = (f.length : Int) := rfl
  have lg : len g = (g.length : Int) := rfl
  simp only [pure_eq_ok, bind_ok_right]
  by_cases c0 : len g - 1 < 1
  · rw [if_pos c0]
  rw [if_neg c0]
  by_cases c3 : len f - (len g - 1) < 1
  · rw [if_pos c3]
    have a3 : ¬ len g = 0 := by omega
    have a4 : len f - 1 < len g - 1 := by omega
    unfold Shared.gf_div Shared.gf_degree
    simp only [pure_eq_ok, ok_bind, a3, a4, not_true_eq_false, not_false_eq_true, if_true, if_false]
  rw [if_neg c3]
  obtain ⟨dg, hdg⟩ : ∃ dg : Nat, g.length = dg + 1 := ⟨g.length - 1, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n : Nat, f.length = n + dg := ⟨f.length - dg, by omega⟩
  by_cases n1 : len f - (len g - 1) = 1
  · obtain rfl : n = 1 := by omega
    rw [if_pos n1]; exact rem_one E f g p K dg hdg hn
  rw [if_neg n1]
  by_cases n2 : len f - (len g - 1) = 2
  · obtain rfl : n = 2 := by omega
    rw [if_pos n2]; exact rem_two E f g p K dg (by omega) hdg hn
  rw [if_neg n2]
  by_cases h4 : 4 ≤ len g - 1
  · by_cases h30 : 30 ≤ (len f - (len g - 1)) * (len g - 1)
    · by_cases hp : 0 < p
      · have nf : f ≠ [] := by intro h; subst h; simp at hn; omega
        have ng : g ≠ [] := by intro h; subst h; simp at hdg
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
            have en : len f - (len g - 1) = (n : Int) := by omega
            have P := fun s hs hB => rem_packed E f g p s Mf Mg K n dg hdg hn (by omega) hp hs hMf hMg bf bg hB
            simp only [h4, h30, hp, if_true, emf, emg, eMf, eMg, ok_bind, h0, h1, decide_true]
            rw [en]
            by_cases b1 : Mf + (n : Int) * p * Mg < 65536
            · rw [if_pos b1]; exact P 16 (by decide) (Int.lt_of_lt_of_le b1 (by decide))
            rw [if_neg b1]
            by_cases b2 : Mf + (n : Int) * p * Mg < 16777216
            · rw [if_pos b2]; exact P 24 (by decide) (Int.lt_of_lt_of_le b2 (by decide))
            rw [if_neg b2]
            by_cases b3 : Mf + (n : Int) * p * Mg < 4294967296
            · rw [if_pos b3]; exact P 32 (by decide) (Int.lt_of_lt_of_le b3 (by decide))
            rw [if_neg b3]
            by_cases b4 : Mf + (n : Int) * p * Mg < 281474976710656
            · rw [if_pos b4]; exact P 48 (by decide) (Int.lt_of_lt_of_le b4 (by decide))
            rw [if_neg b4]
            by_cases b5 : Mf + (n : Int) * p * Mg < 18446744073709551616
            · rw [if_pos b5]; exact P 64 (by decide) (Int.lt_of_lt_of_le b5 (by decide))
            rw [if_neg b5]
            by_cases b6 : 100 ≤ (n : Int) * (len g - 1) ∧ Mf + (n : Int) * p * Mg < 340282366920938463463374607431768211456
            · rw [if_pos b6]; exact P 128 (by decide) (Int.lt_of_lt_of_le b6.2 (by decide))
            rw [if_neg b6]
          · simp [h4, h30, hp, emf, emg, h0, h1]
        · simp [h4, h30, hp, emf, h0]
      · simp [h4, h30, hp]
    · simp [h4, h30]
  · simp [h4]

theorem main : Prog.Statement := by
  intro F _ E f p K
  unfold New.gf_sqf_p Old.gf_sqf_p Old.gf_gcd Old.gf_rem
  simp only [rem_eq, pure_eq_ok, bind_ok_right]
  apply bind_congr_right
  intro u _
  by_cases h : len u.2 = 0
  · simp only [h, not_true_eq_false, not_false_eq_true, if_true]
  · simp only [h, not_true_eq_false, not_false_eq_true, if_false]
    apply bind_congr_right
    intro g _
    generalize whileStep (ρ := Empty) _ _ = w
    cases w with
    | error e => rfl
    | ok s =>
      cases s with
      | inr r => exact nomatch r
      | inl s =>
        simp only [ok_bind]
        generalize Shared.gf_monic E _ p K = z
        cases z <;> rfl
