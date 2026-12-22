theorem pyGet_nat {α : Type} {xs : List α} {k : Nat} {x : α} (h : xs[k]? = some x) : pyGet xs (k : Int) = .ok x := by
  obtain ⟨hk, hv⟩ := List.getElem?_eq_some_iff.mp h
  simp [pyGet, pyPos, hk, hv]

theorem foldlM_map' {α β σ : Type} (g : α → β) (f : σ → β → Res σ) (xs : List α) (s : σ) :
    List.foldlM (m := Res) f s (xs.map g) = List.foldlM (m := Res) (fun s x => f s (g x)) s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, foldlM_cons, foldlM_cons]
    exact bind_congr_right fun a _ => ih a

theorem mapM_map' {α β γ : Type} (g : α → β) (f : β → Res γ) (xs : List α) :
    List.mapM (m := Res) f (xs.map g) = List.mapM (m := Res) (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, mapM_cons', mapM_cons', ih]

theorem enum_fst {α : Type} (xs : List α) : pyRange 0 (len xs) = (pyEnum xs).map Prod.fst := by
  have e : (Prod.fst ∘ fun p : α × Nat => ((p.2 : Int), p.1)) = (fun k : Nat => (k : Int)) ∘ Prod.snd := rfl
  unfold pyEnum pyRange len
  rw [List.map_map, e, ← List.map_map, List.zipIdx_map_snd, ← List.range_eq_range']
  simp

theorem mem_enum {α : Type} {xs : List α} {p : Int × α} (h : p ∈ pyEnum xs) :
    ∃ k : Nat, p.1 = (k : Int) ∧ xs[k]? = some p.2 := by
  unfold pyEnum at h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
  exact ⟨q.2, rfl, List.mem_zipIdx_iff_getElem?.mp hq⟩

theorem get_enum {α : Type} {xs : List α} {p : Int × α} (h : p ∈ pyEnum xs) : pyGet xs p.1 = .ok p.2 := by
  obtain ⟨k, h1, h2⟩ := mem_enum h
  rw [h1]; exact pyGet_nat h2

def G : List Int → Int → Int
  | [], _ => 0
  | a :: f, k => if k = 0 then a else G f (k - 1)

def C : List Int → List Int → Int → Int
  | [], _, _ => 0
  | a :: f, g, k => a * G g k + C f g (k - 1)

theorem G_nil (k : Int) : G [] k = 0 := rfl
theorem G_cons_zero (a : Int) (f : List Int) : G (a :: f) 0 = a := by simp [G]
theorem G_cons_ne {a : Int} {f : List Int} {k : Int} (h : k ≠ 0) : G (a :: f) k = G f (k - 1) := by simp [G, h]
theorem C_nil (g : List Int) (k : Int) : C [] g k = 0 := rfl
theorem C_cons (a : Int) (f g : List Int) (k : Int) : C (a :: f) g k = a * G g k + C f g (k - 1) := rfl

theorem G_neg (f : List Int) : ∀ k : Int, k < 0 → G f k = 0 := by
  induction f with
  | nil => intro k _; rfl
  | cons a f ih => intro k hk; rw [G_cons_ne (by omega)]; exact ih _ (by omega)

theorem G_big (f : List Int) : ∀ k : Int, len f ≤ k → G f k = 0 := by
  induction f with
  | nil => intro k _; rfl
  | cons a f ih =>
    intro k hk
    rw [len_cons] at hk
    have := len_nonneg f
    rw [G_cons_ne (by omega)]; exact ih _ (by omega)

theorem G_get (f : List Int) : ∀ k : Nat, k < f.length → f[k]? = some (G f (k : Int)) := by
  induction f with
  | nil => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | cons a f ih =>
    intro k hk
    cases k with
    | zero => simp [G]
    | succ n =>
      have e : ((n + 1 : Nat) : Int) - 1 = (n : Int) := by omega
      rw [List.getElem?_cons_succ, G_cons_ne (by omega), e]
      exact ih n (by rw [List.length_cons] at hk; omega)

theorem pyGet_G (f : List Int) (i : Int) (h0 : 0 ≤ i) (h1 : i < len f) : pyGet f i = .ok (G f i) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  exact pyGet_nat (G_get f k (by unfold len at h1; omega))

theorem ext_G {f g : List Int} (hl : f.length = g.length) (h : ∀ k : Nat, k < f.length → G f (k : Int) = G g (k : Int)) : f = g := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < f.length
  · rw [G_get f k hk, G_get g k (by omega), h k hk]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem G_set (h : List Int) : ∀ (k : Nat) (v j : Int), k < h.length → G (h.set k v) j = if j = (k : Int) then v else G h j := by
  induction h with
  | nil => intro k v j hk; exact absurd hk (Nat.not_lt_zero k)
  | cons a h ih =>
    intro k v j hk
    cases k with
    | zero =>
      rw [List.set_cons_zero]
      by_cases hj : j = 0
      · subst hj; simp [G]
      · rw [G_cons_ne hj, if_neg (by omega), G_cons_ne hj]
    | succ n =>
      rw [List.set_cons_succ]
      by_cases hj : j = 0
      · subst hj; rw [G_cons_zero, if_neg (by omega), G_cons_zero]
      · rw [G_cons_ne hj, G_cons_ne hj, ih n v (j - 1) (by rw [List.length_cons] at hk; omega)]
        by_cases hn : j = ((n + 1 : Nat) : Int)
        · rw [if_pos hn, if_pos (by omega)]
        · rw [if_neg hn, if_neg (by omega)]

theorem modify_ok (h : List Int) (k : Int) (f : Int → Res Int) (y : Int) (h0 : 0 ≤ k) (h1 : k < len h)
    (hf : f (G h k) = .ok y) : pyModify h k f = .ok (h.set k.toNat y) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hn : n < h.length := by unfold len at h1; omega
  have hp : pyPos h.length (n : Int) = some n := by
    unfold pyPos
    rw [if_pos h0, if_pos (by omega)]
    simp
  unfold pyModify
  rw [hp]
  simp only [G_get h n hn, hf, ok_bind, pure_eq_ok]
  simp

theorem G_replicate (n : Nat) : ∀ k : Int, G (List.replicate n 0) k = 0 := by
  induction n with
  | zero => intro k; rfl
  | succ n ih =>
    intro k
    rw [List.replicate_succ]
    by_cases h : k = 0
    · subst h; rw [G_cons_zero]
    · rw [G_cons_ne h, ih]

theorem G_map_range (φ : Nat → Int) (n k : Nat) (hk : k < n) : G ((List.range n).map φ) (k : Int) = φ k := by
  have h := G_get ((List.range n).map φ) k (by simpa using hk)
  have h' : ((List.range n).map φ)[k]? = some (φ k) := by simp [hk]
  rw [h'] at h
  exact (Option.some.inj h).symm

/-! The coefficient of a product is symmetric. -/

theorem C_nil_right (f : List Int) : ∀ k, C f [] k = 0 := by
  induction f with
  | nil => intro k; rfl
  | cons a f ih => intro k; rw [C_cons, ih, G_nil, Int.mul_zero]; rfl

theorem C_cons_right (f : List Int) (b : Int) (g : List Int) : ∀ k, C f (b :: g) k = b * G f k + C f g (k - 1) := by
  induction f with
  | nil => intro k; rw [C_nil, C_nil, G_nil, Int.mul_zero]; rfl
  | cons a f ih =>
    intro k
    rw [C_cons, C_cons, ih]
    by_cases hk : k = 0
    · subst hk
      rw [G_cons_zero, G_cons_zero, G_neg f (0 - 1) (by omega), G_neg g (0 - 1) (by omega), Int.mul_zero, Int.mul_zero, Int.mul_comm a b]
    · rw [G_cons_ne hk, G_cons_ne hk]; omega

theorem C_comm (f g : List Int) : ∀ k, C f g k = C g f k := by
  induction g with
  | nil => intro k; rw [C_nil_right, C_nil]
  | cons b g ih => intro k; rw [C_cons_right, C_cons, ih]

/-! Sums over ranges. -/

def S (T : Int → Int) : Int → Nat → Int
  | _, 0 => 0
  | a, n + 1 => T a + S T (a + 1) n

theorem S_zero' (T : Int → Int) (a : Int) : S T a 0 = 0 := rfl
theorem S_succ (T : Int → Int) (a : Int) (n : Nat) : S T a (n + 1) = T a + S T (a + 1) n := rfl

theorem S_congr {T U : Int → Int} (n : Nat) : ∀ a : Int, (∀ j, a ≤ j → j < a + n → T j = U j) → S T a n = S U a n := by
  induction n with
  | zero => intro a _; rfl
  | succ n ih =>
    intro a h
    rw [S_succ, S_succ, h a (by omega) (by omega), ih (a + 1) fun j h1 h2 => h j (by omega) (by omega)]

theorem S_none {T : Int → Int} (n : Nat) : ∀ a : Int, (∀ j, a ≤ j → j < a + n → T j = 0) → S T a n = 0 := by
  induction n with
  | zero => intro a _; rfl
  | succ n ih =>
    intro a h
    rw [S_succ, h a (by omega) (by omega), ih (a + 1) fun j h1 h2 => h j (by omega) (by omega)]; rfl

theorem S_split (T : Int → Int) (m n : Nat) : ∀ a : Int, S T a (m + n) = S T a m + S T (a + m) n := by
  induction m with
  | zero =>
    intro a
    have e : a + ((0 : Nat) : Int) = a := by omega
    rw [Nat.zero_add, S_zero', e, Int.zero_add]
  | succ m ih =>
    intro a
    have e : a + 1 + (m : Int) = a + ((m + 1 : Nat) : Int) := by omega
    rw [show m + 1 + n = (m + n) + 1 by omega, S_succ, S_succ, ih, e, Int.add_assoc]

theorem S_shift (T : Int → Int) (n : Nat) : ∀ a : Int, S T (a + 1) n = S (fun j => T (j + 1)) a n := by
  induction n with
  | zero => intro a; rfl
  | succ n ih => intro a; rw [S_succ, S_succ, ih]

theorem S_snoc (T : Int → Int) (n : Nat) (a : Int) : S T a (n + 1) = S T a n + T (a + n) := by
  rw [S_split T n 1 a, S_succ, S_zero', Int.add_zero]

theorem S_reflect {T U : Int → Int} (m : Nat) : ∀ a b : Int, (∀ j, a ≤ j → j < a + m → T j = U (a + b + m - 1 - j)) →
    S T a m = S U b m := by
  induction m with
  | zero => intro a b _; rfl
  | succ m ih =>
    intro a b h
    rw [S_succ, S_snoc, h a (by omega) (by omega),
      show a + b + ((m + 1 : Nat) : Int) - 1 - a = b + (m : Int) by omega,
      ih (a + 1) b fun j h1 h2 => by
        rw [h j (by omega) (by omega)]
        congr 1; omega]
    exact Int.add_comm _ _

theorem C_eq_S (g : List Int) (f : List Int) : ∀ k : Int, C f g k = S (fun j => G f j * G g (k - j)) 0 f.length := by
  induction f with
  | nil => intro k; rfl
  | cons a f ih =>
    intro k
    rw [C_cons, List.length_cons, S_succ, S_shift, ih (k - 1), G_cons_zero, Int.sub_zero]
    congr 1
    apply S_congr
    intro j h1 _
    rw [G_cons_ne (by omega), show j + 1 - 1 = j by omega, show k - (j + 1) = k - 1 - j by omega]

theorem C_window (f g : List Int) (i lo hi : Int) (h0 : 0 ≤ lo) (h1 : lo ≤ hi) (h2 : hi ≤ len f)
    (hl : lo = 0 ∨ len g ≤ i - lo + 1) (hr : hi = len f ∨ i < hi) :
    S (fun j => G f j * G g (i - j)) lo (hi - lo).toNat = C f g i := by
  have hlen : len f = (f.length : Int) := rfl
  rw [C_eq_S, show f.length = lo.toNat + ((hi - lo).toNat + (f.length - hi.toNat)) by omega, S_split, S_split,
    show (0 : Int) + (lo.toNat : Int) = lo by omega, show lo + ((hi - lo).toNat : Int) = hi by omega,
    S_none lo.toNat 0 (fun j a b => by
      show G f j * G g (i - j) = 0
      rw [G_big g (i - j) (by omega), Int.mul_zero]),
    S_none (f.length - hi.toNat) hi (fun j a b => by
      show G f j * G g (i - j) = 0
      rw [G_neg g (i - j) (by omega), Int.mul_zero])]
  omega

/-! Loops over ranges. -/

theorem mem_range {a b x : Int} (h : x ∈ pyRange a b) : a ≤ x ∧ x < b := by
  unfold pyRange at h
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp hk
  omega

theorem range_cons (lo : Int) (n : Nat) : ((List.range (n + 1)).map fun k : Nat => lo + (k : Int)) =
    lo :: (List.range n).map (fun k : Nat => (lo + 1) + (k : Int)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left
    intro k _
    show lo + ((k + 1 : Nat) : Int) = lo + 1 + (k : Int)
    omega

theorem sum_loop (T : Int → Int) (step : Int → Int → Res Int) (n : Nat) : ∀ (lo c : Int),
    (∀ c j, lo ≤ j → j < lo + n → step c j = .ok (c + T j)) →
    List.foldlM (m := Res) step c ((List.range n).map fun k : Nat => lo + (k : Int)) = .ok (c + S T lo n) := by
  induction n with
  | zero => intro lo c _; simp [S]
  | succ n ih =>
    intro lo c h
    rw [range_cons, foldlM_cons, h c lo (by omega) (by omega), ok_bind,
      ih (lo + 1) _ fun c j h1 h2 => h c j (by omega) (by omega), S_succ, Int.add_assoc]

theorem sum_range (T : Int → Int) (step : Int → Int → Res Int) (lo hi c : Int)
    (h : ∀ c j, lo ≤ j → j < hi → step c j = .ok (c + T j)) :
    List.foldlM (m := Res) step c (pyRange lo hi) = .ok (c + S T lo (hi - lo).toNat) := by
  unfold pyRange
  exact sum_loop T step _ lo c fun c j h1 h2 => h c j h1 (by omega)

theorem append_loop {α β : Type} (Φ : α → β) (step : List β → α → Res (List β)) (xs : List α) : ∀ h : List β,
    (∀ h, ∀ x ∈ xs, step h x = .ok (h ++ [Φ x])) → List.foldlM (m := Res) step h xs = .ok (h ++ xs.map Φ) := by
  induction xs with
  | nil => intro h _; simp
  | cons x xs ih =>
    intro h hs
    rw [foldlM_cons, hs h x (by simp), ok_bind, ih _ fun h y hy => hs h y (by simp [hy])]
    simp

def conv (f g : List Int) : List Int := (List.range (f.length + g.length - 1)).map fun k : Nat => C f g (k : Int)

theorem conv_length (f g : List Int) : (conv f g).length = f.length + g.length - 1 := by simp [conv]

theorem conv_of_range (f g : List Int) (n : Int) (h : n.toNat = f.length + g.length - 1) :
    (pyRange 0 n).map (C f g) = conv f g := by
  unfold pyRange conv
  rw [Int.sub_zero, h, List.map_map]
  apply List.map_congr_left
  intro k _
  show C f g (0 + (k : Int)) = C f g (k : Int)
  rw [Int.zero_add]

theorem conv_eq {h f g : List Int} (hl : h.length = f.length + g.length - 1) (hc : ∀ k : Int, G h k = C f g k) : h = conv f g := by
  apply ext_G (by rw [hl, conv_length])
  intro k hk
  rw [hc]
  unfold conv
  rw [G_map_range _ _ k (by omega)]

theorem conv_comm (f g : List Int) : conv f g = conv g f := by
  unfold conv
  rw [Nat.add_comm f.length]
  exact List.map_congr_left fun k _ => C_comm f g k

/-! Row by row. -/

theorem row {σ : Type} (enc : List Int → Int → σ) (m : Int) (step : σ → Int → Res σ)
    (hstep : ∀ h k b, 0 ≤ k → k < len h → step (enc h k) b = .ok (enc (h.set k.toNat (G h k + m * b)) (k + 1)))
    (g : List Int) : ∀ (h : List Int) (k : Int), 0 ≤ k → k + len g ≤ len h →
    ∃ h' k', List.foldlM (m := Res) step (enc h k) g = .ok (enc h' k') ∧ h'.length = h.length ∧
      ∀ j, G h' j = G h j + m * G g (j - k) := by
  induction g with
  | nil => intro h k _ _; exact ⟨h, k, rfl, rfl, fun j => by rw [G_nil, Int.mul_zero, Int.add_zero]⟩
  | cons b g ih =>
    intro h k h0 h1
    rw [len_cons] at h1
    have hg := len_nonneg g
    have hk : k.toNat < h.length := by unfold len at *; omega
    obtain ⟨h', k', run, hl, hv⟩ := ih (h.set k.toNat (G h k + m * b)) (k + 1) (by omega)
      (by unfold len at *; rw [List.length_set]; omega)
    refine ⟨h', k', ?_, by rw [hl, List.length_set], fun j => ?_⟩
    · rw [foldlM_cons, hstep h k b h0 (by omega), ok_bind, run]
    · rw [hv, G_set _ _ _ _ hk, show ((k.toNat : Nat) : Int) = k by omega]
      by_cases hj : j = k
      · subst hj
        rw [if_pos rfl, G_neg g _ (by omega), Int.sub_self, G_cons_zero, Int.mul_zero, Int.add_zero]
      · rw [if_neg hj, G_cons_ne (by omega), show j - (k + 1) = j - k - 1 by omega]

theorem rows (g : List Int) (step : List Int × Int → Int → Res (List Int × Int))
    (hstep : ∀ h i a, 0 ≤ i → i + len g ≤ len h → ∃ h', step (h, i) a = .ok (h', i + 1) ∧ h'.length = h.length ∧
      ∀ j, G h' j = G h j + a * G g (j - i))
    (f : List Int) : ∀ (h : List Int) (i : Int), 0 ≤ i → 1 ≤ len g → i + len f + len g - 1 ≤ len h →
    ∃ h' i', List.foldlM (m := Res) step (h, i) f = .ok (h', i') ∧ h'.length = h.length ∧ ∀ j, G h' j = G h j + C f g (j - i) := by
  induction f with
  | nil => intro h i _ _ _; exact ⟨h, i, rfl, rfl, fun j => by rw [C_nil, Int.add_zero]⟩
  | cons a f ih =>
    intro h i h0 hg h1
    rw [len_cons] at h1
    have hf := len_nonneg f
    obtain ⟨h1', run1, hl1, hv1⟩ := hstep h i a h0 (by omega)
    obtain ⟨h', i', run, hl, hv⟩ := ih h1' (i + 1) (by omega) hg (by unfold len at *; omega)
    refine ⟨h', i', ?_, by omega, fun j => ?_⟩
    · rw [foldlM_cons, run1, ok_bind, run]
    · rw [hv, hv1, C_cons, show j - (i + 1) = j - i - 1 by omega, Int.add_assoc]

/-! Kronecker substitution. -/

def ev (B : Int) (f : List Int) : Int := f.foldl (fun x c => x * B + c) 0

theorem ev_snoc (B : Int) (f : List Int) (a : Int) : ev B (f ++ [a]) = ev B f * B + a := by
  unfold ev; rw [List.foldl_append]; rfl

theorem ev_from (B : Int) (f : List Int) : ∀ x : Int, f.foldl (fun x c => x * B + c) x = x * B ^ f.length + ev B f := by
  induction f with
  | nil => intro x; simp [ev]
  | cons a f ih =>
    intro x
    unfold ev
    rw [List.foldl_cons, List.foldl_cons, ih, ih (0 * B + a), List.length_cons, Int.pow_succ,
      Int.zero_mul, Int.zero_add, Int.add_mul, Int.mul_assoc, Int.mul_comm B, Int.add_assoc]

theorem ev_cons (B a : Int) (f : List Int) : ev B (a :: f) = a * B ^ f.length + ev B f := by
  have h := ev_from B f (0 * B + a)
  rw [Int.zero_mul, Int.zero_add] at h
  unfold ev at *
  rw [List.foldl_cons, Int.zero_mul, Int.zero_add]
  exact h

def Ef (B : Int) (φ : Int → Int) : Nat → Int
  | 0 => 0
  | n + 1 => Ef B φ n * B + φ (n : Int)

theorem Ef_succ (B : Int) (φ : Int → Int) (n : Nat) : Ef B φ (n + 1) = Ef B φ n * B + φ (n : Int) := rfl

theorem ev_map (B : Int) (φ : Int → Int) (n : Nat) : ev B ((List.range n).map fun k : Nat => φ (k : Int)) = Ef B φ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, ev_snoc, ih, Ef_succ]

theorem ev_G (B : Int) (g : List Int) : ev B g = Ef B (G g) g.length := by
  rw [← ev_map]
  congr 1
  apply ext_G (by simp)
  intro k hk
  exact (G_map_range (fun k : Nat => G g (k : Int)) _ k hk).symm

theorem Ef_lin (B a : Int) (φ ψ : Int → Int) (n : Nat) : Ef B (fun k => a * φ k + ψ k) n = a * Ef B φ n + Ef B ψ n := by
  induction n with
  | zero => simp [Ef]
  | succ n ih =>
    rw [Ef_succ, Ef_succ, Ef_succ, ih, Int.add_mul, Int.mul_add, Int.mul_assoc]; omega

theorem Ef_shift (B : Int) (φ : Int → Int) (h : φ (-1) = 0) (n : Nat) : Ef B (fun k => φ (k - 1)) (n + 1) = Ef B φ n := by
  induction n with
  | zero =>
    rw [Ef_succ]
    show 0 * B + φ (((0 : Nat) : Int) - 1) = 0
    rw [show ((0 : Nat) : Int) - 1 = -1 by omega, h, Int.zero_mul]; rfl
  | succ n ih =>
    rw [Ef_succ, ih, Ef_succ]
    show Ef B φ n * B + φ (((n + 1 : Nat) : Int) - 1) = _
    rw [show ((n + 1 : Nat) : Int) - 1 = (n : Int) by omega]

theorem Ef_tail (B : Int) (φ : Int → Int) (m : Nat) (h : ∀ k : Int, (m : Int) ≤ k → φ k = 0) (t : Nat) :
    Ef B φ (m + t) = Ef B φ m * B ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc, Ef_succ, ih, h _ (by omega), Int.pow_succ, Int.add_zero, Int.mul_assoc]

theorem Ef_null (B : Int) (n : Nat) : Ef B (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Ef_succ, ih, Int.zero_mul]; rfl

theorem Ef_C (B : Int) (g : List Int) (hg : 1 ≤ g.length) (f : List Int) :
    Ef B (C f g) (f.length + g.length - 1) = ev B f * ev B g := by
  induction f with
  | nil =>
    have : C [] g = fun _ => 0 := funext fun k => C_nil g k
    rw [this, Ef_null]
    show 0 = 0 * _
    rw [Int.zero_mul]
  | cons a f ih =>
    have e : C (a :: f) g = fun k => a * G g k + (fun k => C f g (k - 1)) k := funext fun k => C_cons a f g k
    have e1 : (a :: f).length + g.length - 1 = (f.length + g.length - 1) + 1 := by rw [List.length_cons]; omega
    have e2 : (f.length + g.length - 1) + 1 = g.length + f.length := by omega
    have hC : C f g (-1) = 0 := by
      rw [C_eq_S]
      exact S_none _ _ fun j h1 _ => by
        show G f j * G g (-1 - j) = 0
        rw [G_neg g _ (by omega), Int.mul_zero]
    rw [e, e1, Ef_lin, Ef_shift B (C f g) hC, ih, e2, Ef_tail B (G g) g.length (fun k hk => G_big g k hk), ← ev_G, ev_cons,
      Int.add_mul, Int.mul_assoc, Int.mul_comm (B ^ f.length)]

theorem ev_conv (B : Int) (f g : List Int) (hg : 1 ≤ g.length) : ev B (conv f g) = ev B f * ev B g := by
  unfold conv; rw [ev_map, Ef_C B g hg f]

theorem shr_digit (q d half B : Int) (hB : B = 2 * half) (h0 : 0 ≤ d + half) (h1 : d + half < B) :
    Int.fdiv (q * B + d + half) B = q := by
  have pos : 0 < B := by omega
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega), show q * B + d + half = (d + half) + q * B by omega,
    Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt h0 h1, Int.zero_add]

theorem unpack_loop {α : Type} (B half : Int) (hB : B = 2 * half) (step : Int × List Int → α → Res (Int × List Int))
    (hstep : ∀ x h a, step (x, h) a = .ok (Int.fdiv (x + half) B, h ++ [x + half - Int.fdiv (x + half) B * B - half]))
    (r : List Int) : ∀ (xs : List α) (acc : List Int), xs.length = r.length → (∀ d ∈ r, 0 ≤ d + half ∧ d + half < B) →
    ∃ x', List.foldlM (m := Res) step (ev B r.reverse, acc) xs = .ok (x', acc ++ r) := by
  induction r with
  | nil =>
    intro xs acc hl _
    cases xs with
    | nil => exact ⟨_, by rw [List.append_nil]; rfl⟩
    | cons x xs => simp at hl
  | cons d r ih =>
    intro xs acc hl hd
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      have hd0 := hd d (by simp)
      obtain ⟨x', run⟩ := ih xs (acc ++ [d]) (by simpa using hl) fun e he => hd e (by simp [he])
      refine ⟨x', ?_⟩
      rw [foldlM_cons, hstep, List.reverse_cons, ev_snoc, shr_digit _ d half B hB hd0.1 hd0.2, ok_bind,
        show ev B r.reverse * B + d + half - ev B r.reverse * B - half = d by omega, run]
      simp

def unStep (half B : Int) (st : Int × List Int) (_ : Int) : Res (Int × List Int) :=
  .ok (Int.fdiv (st.1 + half) B, st.2 ++ [st.1 + half - Int.fdiv (st.1 + half) B * B - half])

/-! Bounds. -/

theorem mul_bound {a b A M : Int} (h1 : -A ≤ a) (h2 : a ≤ A) (h3 : -M ≤ b) (h4 : b ≤ M) : -(A * M) ≤ a * b ∧ a * b ≤ A * M := by
  have p1 := Int.mul_nonneg (show 0 ≤ A - a by omega) (show 0 ≤ M + b by omega)
  have p2 := Int.mul_nonneg (show 0 ≤ A + a by omega) (show 0 ≤ M - b by omega)
  have p3 := Int.mul_nonneg (show 0 ≤ A - a by omega) (show 0 ≤ M - b by omega)
  have p4 := Int.mul_nonneg (show 0 ≤ A + a by omega) (show 0 ≤ M + b by omega)
  simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add] at p1 p2 p3 p4
  constructor <;> omega

theorem G_bound {M : Int} (hM : 0 ≤ M) (g : List Int) (h : ∀ b ∈ g, -M ≤ b ∧ b ≤ M) : ∀ k, -M ≤ G g k ∧ G g k ≤ M := by
  induction g with
  | nil => intro k; rw [G_nil]; omega
  | cons b g ih =>
    intro k
    by_cases hk : k = 0
    · subst hk; rw [G_cons_zero]; exact h b (by simp)
    · rw [G_cons_ne hk]; exact ih (fun c hc => h c (by simp [hc])) _

theorem C_bound {A M : Int} (g : List Int) (hg : ∀ k, -M ≤ G g k ∧ G g k ≤ M) (f : List Int) (hf : ∀ a ∈ f, -A ≤ a ∧ a ≤ A) :
    ∀ k, -(len f * (A * M)) ≤ C f g k ∧ C f g k ≤ len f * (A * M) := by
  induction f with
  | nil => intro k; rw [C_nil, len_nil, Int.zero_mul]; omega
  | cons a f ih =>
    intro k
    have h1 := ih (fun c hc => hf c (by simp [hc])) (k - 1)
    have ha := hf a (by simp)
    have hb := hg k
    have h2 := mul_bound ha.1 ha.2 hb.1 hb.2
    rw [C_cons, len_cons, Int.add_mul, Int.one_mul]
    omega

theorem foldl_max_ge (xs : List Int) : ∀ x : Int, x ≤ xs.foldl max x ∧ ∀ a ∈ xs, a ≤ xs.foldl max x := by
  induction xs with
  | nil => intro x; exact ⟨Int.le_refl _, fun a ha => by simp at ha⟩
  | cons y xs ih =>
    intro x
    have h := ih (max x y)
    rw [List.foldl_cons]
    refine ⟨by omega, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · exact h.2 a ha

theorem foldl_min_le (xs : List Int) : ∀ x : Int, xs.foldl min x ≤ x ∧ ∀ a ∈ xs, xs.foldl min x ≤ a := by
  induction xs with
  | nil => intro x; exact ⟨Int.le_refl _, fun a ha => by simp at ha⟩
  | cons y xs ih =>
    intro x
    have h := ih (min x y)
    rw [List.foldl_cons]
    refine ⟨by omega, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · exact h.2 a ha

/-- The two scans of a nonempty list, and what they say about its items. -/
theorem scans (f : List Int) (hf : 1 ≤ f.length) : ∃ u v, pyMaxInts f = .ok u ∧ pyMinInts f = .ok v ∧ 0 ≤ max u (-v) ∧
    ∀ a ∈ f, -(max u (-v)) ≤ a ∧ a ≤ max u (-v) := by
  cases f with
  | nil => simp at hf
  | cons x xs =>
    have h1 := foldl_max_ge xs x
    have h2 := foldl_min_le xs x
    refine ⟨_, _, rfl, rfl, by omega, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · have := h1.2 a ha
      have := h2.2 a ha
      omega

section Helpers
variable {F : Type} [Flt F]

theorem pack_eq (E : Ext F) (f : List Int) (w : Int) (hw : 0 ≤ w) : New._dup_pack E f w = .ok (ev (2 ^ w.toNat) f) := by
  have hs : ∀ x, pyShl x w = .ok (x * 2 ^ w.toNat) := fun x => by unfold pyShl; rw [if_neg (by omega)]
  unfold New._dup_pack ev
  simp only [hs, ok_bind, pure_eq_ok, bind_ok_right]
  exact foldlM_ok (fun x c => x * 2 ^ w.toNat + c) f 0

theorem unpack_eq (E : Ext F) (h : List Int) (n w : Int) (hw : 1 ≤ w) (hn : n.toNat = h.length)
    (hd : ∀ d ∈ h, -(2 ^ (w - 1).toNat) ≤ d ∧ d < 2 ^ (w - 1).toNat) :
    New._dup_unpack E (ev (2 ^ w.toNat) h) n w = .ok h := by
  have hs : ∀ x, pyShl x w = .ok (x * 2 ^ w.toNat) := fun x => by unfold pyShl; rw [if_neg (by omega)]
  have hr : ∀ x, pyShr x w = .ok (Int.fdiv x (2 ^ w.toNat)) := fun x => by unfold pyShr; rw [if_neg (by omega)]
  have hh : pyShl 1 (w - 1) = .ok (2 ^ (w - 1).toNat) := by unfold pyShl; rw [if_neg (by omega), Int.one_mul]
  have hB : (2 : Int) ^ w.toNat = 2 * 2 ^ (w - 1).toNat := by
    rw [show w.toNat = (w - 1).toNat + 1 by omega, Int.pow_succ, Int.mul_comm]
  unfold New._dup_unpack
  simp only [hs, hr, hh, ok_bind, pure_eq_ok]
  obtain ⟨x', run⟩ := unpack_loop (2 ^ w.toNat) (2 ^ (w - 1).toNat) hB (unStep (2 ^ (w - 1).toNat) (2 ^ w.toNat)) (fun x h a => rfl)
    h.reverse (pyRange 0 n) [] (by unfold pyRange; simp [hn]) (fun d hd' => by have := hd d (by simpa using hd'); omega)
  rw [List.reverse_reverse, List.nil_append] at run
  have done : (List.foldlM (m := Res) (unStep (2 ^ (w - 1).toNat) (2 ^ w.toNat)) (ev (2 ^ w.toNat) h, []) (pyRange 0 n) >>=
      fun st => Except.ok (List.reverse st.2)) = (.ok h : Res (List Int)) := by
    rw [run, ok_bind, List.reverse_reverse]
  exact done

/-- One multiplication of big integers gives the product when `2 ^ (w - 1)` is above the bound. -/
theorem kron_eq (E : Ext F) (f g : List Int) (w n A M : Int) (hw : 1 ≤ w) (hf : 1 ≤ f.length) (hg : 1 ≤ g.length)
    (hn : n = len f + len g - 1) (hA : ∀ a ∈ f, -A ≤ a ∧ a ≤ A) (hM0 : 0 ≤ M) (hM : ∀ a ∈ g, -M ≤ a ∧ a ≤ M)
    (hb : len f * A * M < 2 ^ (w - 1).toNat) :
    New._dup_unpack E (ev (2 ^ w.toNat) f * ev (2 ^ w.toNat) g) n w = .ok (conv f g) := by
  rw [← ev_conv _ f g hg]
  apply unpack_eq E _ _ _ hw
  · rw [conv_length, hn]; unfold len; omega
  · intro d hd
    unfold conv at hd
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hd
    have h := C_bound g (G_bound hM0 g hM) f hA (k : Int)
    rw [Int.mul_assoc] at hb
    omega

end Helpers

theorem modify_add (h : List Int) (k v : Int) (h0 : 0 ≤ k) (h1 : k < len h) :
    pyModify h k (fun _ => pyGet h k >>= fun u => .ok (u + v)) = .ok (h.set k.toNat (G h k + v)) :=
  modify_ok h k _ _ h0 h1 (by rw [pyGet_G h k h0 h1, ok_bind])

theorem modify_sub (h : List Int) (k v : Int) (h0 : 0 ≤ k) (h1 : k < len h) :
    pyModify h k (fun _ => pyGet h k >>= fun u => .ok (u - v)) = .ok (h.set k.toNat (G h k - v)) :=
  modify_ok h k _ _ h0 h1 (by rw [pyGet_G h k h0 h1, ok_bind])

theorem drop_succ' (f : List Int) : ∀ (n : Nat) (a : Int) (r : List Int), f.drop n = a :: r → f.drop (n + 1) = r := by
  induction f with
  | nil => intro n a r h; simp at h
  | cons x f ih =>
    intro n a r h
    cases n with
    | zero =>
      rw [List.drop_zero] at h
      rw [Nat.zero_add, List.drop_succ_cons, List.drop_zero]
      exact (List.cons.inj h).2
    | succ n =>
      rw [List.drop_succ_cons] at h ⊢
      exact ih n a r h

theorem slice_from (f : List Int) (i : Int) (h : 0 ≤ i) : pySlice f (some i) none = f.drop i.toNat := by
  unfold pySlice pyBound
  simp only [if_pos h, List.take_length]
  rcases Nat.le_total i.toNat f.length with h' | h'
  · rw [Nat.min_eq_left h']
  · rw [Nat.min_eq_right h', List.drop_eq_nil_of_le (Nat.le_refl _), List.drop_eq_nil_of_le h']

def cvInner (a : Int) (st : List Int × Int) (b : Int) : Res (List Int × Int) :=
  pyModify st.1 st.2 (fun _ => pyGet st.1 st.2 >>= fun u => .ok (u + a * b)) >>= fun h => .ok (h, st.2 + 1)

def cvOuter (g : List Int) (st : List Int × Int) (a : Int) : Res (List Int × Int) :=
  (if ¬ (a = 0) then List.foldlM (m := Res) (cvInner a) (st.1, st.2) g >>= fun s => .ok s.1 else .ok st.1) >>= fun h => .ok (h, st.2 + 1)

theorem cv_rows (f g : List Int) (hf : 1 ≤ f.length) (hg : 1 ≤ g.length) (n : Int) (hn : n = len f + len g - 1) :
    (List.foldlM (m := Res) (cvOuter g) (List.replicate n.toNat 0, 0) f >>= fun st => Except.ok st.1) = (.ok (conv f g) : Res (List Int)) := by
  have hn' : n.toNat = f.length + g.length - 1 := by rw [hn]; unfold len; omega
  obtain ⟨h', i', run, hl, hv⟩ := rows g (cvOuter g) (by
    intro h i a h0 h1
    unfold cvOuter
    by_cases ha : a = 0
    · subst ha
      exact ⟨h, by simp, rfl, fun j => by rw [Int.zero_mul, Int.add_zero]⟩
    · obtain ⟨h', k', run, hl, hv⟩ := row (fun h k => (h, k)) a (cvInner a) (by
        intro h k b h0 h1
        unfold cvInner
        simp only [modify_add h k _ h0 h1, ok_bind]) g h i h0 h1
      refine ⟨h', ?_, hl, hv⟩
      simp only [if_pos (show ¬ (a = 0) from ha)]
      have run' : List.foldlM (m := Res) (cvInner a) (h, i) g = .ok (h', k') := run
      rw [run']; rfl) f (List.replicate n.toNat 0) 0 (Int.le_refl 0) (by unfold len; omega)
      (by unfold len; rw [List.length_replicate, hn']; omega)
  rw [run, ok_bind]
  congr 1
  apply conv_eq
  · rw [hl, List.length_replicate, hn']
  · intro k; rw [hv, G_replicate, Int.zero_add, Int.sub_zero]

theorem p29 : (2 : Int) ^ ((30 : Int) - 1).toNat = 536870912 := by first | rfl | decide | simp
theorem p59 : (2 : Int) ^ ((60 : Int) - 1).toNat = 576460752303423488 := by first | rfl | decide | simp
theorem p119 : (2 : Int) ^ ((120 : Int) - 1).toNat = 664613997892457936451903530140172288 := by first | rfl | decide | simp

theorem conv_dense {F : Type} [Flt F] (E : Ext F) (f g : List Int) (hf : 1 ≤ f.length) (hg : 1 ≤ g.length) :
    New._dup_conv E f g = .ok (conv f g) := by
  have R := cv_rows f g hf hg _ rfl
  unfold New._dup_conv
  by_cases h8 : 8 ≤ len f ∧ 8 ≤ len g
  · obtain ⟨u1, v1, hu1, hv1, _, ha1⟩ := scans f hf
    obtain ⟨u2, v2, hu2, hv2, hm2, ha2⟩ := scans g hg
    simp only [if_pos h8, hu1, hv1, hu2, hv2, ok_bind, bind_ok_right, pure_eq_ok]
    by_cases b1 : len f * max u1 (-v1) * max u2 (-v2) < 536870912
    · simp only [if_pos b1, pack_eq E _ 30 (by omega), ok_bind]
      exact kron_eq E f g 30 _ _ _ (by omega) hf hg rfl ha1 hm2 ha2 (by rw [p29]; exact b1)
    · by_cases b2 : len f * max u1 (-v1) * max u2 (-v2) < 576460752303423488
      · simp only [if_neg b1, if_pos b2, pack_eq E _ 60 (by omega), ok_bind]
        exact kron_eq E f g 60 _ _ _ (by omega) hf hg rfl ha1 hm2 ha2 (by rw [p59]; exact b2)
      · by_cases b3 : len f * max u1 (-v1) * max u2 (-v2) < 664613997892457936451903530140172288
        · simp only [if_neg b1, if_neg b2, if_pos b3, pack_eq E _ 120 (by omega), ok_bind]
          exact kron_eq E f g 120 _ _ _ (by omega) hf hg rfl ha1 hm2 ha2 (by rw [p119]; exact b3)
        · simp only [if_neg b1, if_neg b2, if_neg b3]
          exact R
  · simp only [if_neg h8]
    exact R

theorem recur_const {α β : Type} {F : (α → Res β) → α → Res β} {a : α} {r : Res β} (h : ∀ self, F self a = r) : recur F a = r := by
  have hs : ∀ n, recRun F (n + 1) a = r := fun n => h _
  unfold recur
  by_cases ex : ∃ n, recRun F n a ≠ .error .diverge
  · rw [dif_pos ex]
    have hc := Classical.choose_spec ex
    revert hc
    generalize Classical.choose ex = m
    intro hc
    cases m with
    | zero => exact absurd rfl hc
    | succ n => exact hs n
  · rw [dif_neg ex]
    by_cases hr : r = .error .diverge
    · exact hr.symm
    · exact absurd ⟨1, by rw [hs 0]; exact hr⟩ ex

theorem pyGet_zero {α : Type} (x : α) (xs : List α) : pyGet (x :: xs) 0 = .ok x :=
  pyGet_nat (xs := x :: xs) (k := 0) rfl

theorem mul_inner (f g : List Int) (i hi : Int) (h0 : 0 ≤ i) (h1 : i < len f + len g - 1) (hf : 1 ≤ len f) (hg : 1 ≤ len g)
    (step : Int → Int → Res Int)
    (hstep : ∀ c j, step c j = (pyGet f j >>= fun u => pyGet g (i - j) >>= fun v => .ok (c + u * v)))
    (e : hi = min (len f - 1) i + 1) :
    List.foldlM (m := Res) step 0 (pyRange (max 0 (i - (len g - 1))) hi) = .ok (C f g i) := by
  subst e
  rw [sum_range (fun j => G f j * G g (i - j)) step _ _ 0 (by
    intro c j a b
    rw [hstep, pyGet_G f j (by omega) (by omega), ok_bind, pyGet_G g (i - j) (by omega) (by omega)]; rfl), Int.zero_add,
    C_window f g i _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]

/-! Working modulo `p`. -/

theorem mod_ok {p : Int} (hp : ¬ (p = 0)) (a : Int) : pyMod a p = .ok (Int.fmod a p) := by unfold pyMod; rw [if_neg hp]
theorem mod_zero (a : Int) : pyMod a 0 = .error .zeroDiv := by unfold pyMod; rw [if_pos rfl]

theorem mapM_ok {α β : Type} (φ : α → β) (f : α → Res β) (xs : List α) (h : ∀ x, f x = .ok (φ x)) :
    List.mapM (m := Res) f xs = .ok (xs.map φ) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [mapM_cons', h, ok_bind, ih, ok_bind, List.map_cons]

theorem mods_ok {p : Int} (hp : ¬ (p = 0)) (xs : List Int) :
    List.mapM (m := Res) (fun a => pyMod a p) xs = .ok (xs.map fun a => Int.fmod a p) := mapM_ok _ _ xs (mod_ok hp)

theorem mods_zero (xs : List Int) (h : 1 ≤ xs.length) : List.mapM (m := Res) (fun a => pyMod a 0) xs = .error .zeroDiv := by
  cases xs with
  | nil => simp at h
  | cons x xs => rw [mapM_cons', mod_zero, error_bind]

theorem modify_gen (h : List Int) (k : Int) (f : Int → Res Int) (h0 : 0 ≤ k) (h1 : k < len h) :
    pyModify h k f = (f (G h k) >>= fun y => .ok (h.set k.toNat y)) := by
  cases hf : f (G h k) with
  | ok y => rw [modify_ok h k f y h0 h1 hf, ok_bind]
  | error e =>
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hn : n < h.length := by unfold len at h1; omega
    have hp : pyPos h.length (n : Int) = some n := by
      unfold pyPos
      rw [if_pos h0, if_pos (by omega)]
      simp
    unfold pyModify
    rw [hp]
    simp only [G_get h n hn, hf, error_bind]

/-- A loop that writes every place of a list once. -/
theorem fill_loop (Ψ : Int → Int) (step : List Int → Int → Res (List Int)) (N : Nat)
    (hstep : ∀ (h : List Int) (i : Int), h.length = N → 0 ≤ i → i < N → step h i = .ok (h.set i.toNat (Ψ i))) (n : Nat) :
    ∀ (lo : Int) (h : List Int), 0 ≤ lo → h.length = N → lo + n ≤ N →
      ∃ h', List.foldlM (m := Res) step h ((List.range n).map fun k : Nat => lo + (k : Int)) = .ok h' ∧ h'.length = N ∧
        ∀ j, G h' j = if lo ≤ j ∧ j < lo + n then Ψ j else G h j := by
  induction n with
  | zero => intro lo h _ hl _; exact ⟨h, rfl, hl, fun j => by rw [if_neg (by omega)]⟩
  | succ n ih =>
    intro lo h h0 hl hn
    obtain ⟨h', run, hl', hv⟩ := ih (lo + 1) (h.set lo.toNat (Ψ lo)) (by omega) (by rw [List.length_set, hl]) (by omega)
    refine ⟨h', ?_, hl', fun j => ?_⟩
    · rw [range_cons, foldlM_cons, hstep h lo hl h0 (by omega), ok_bind, run]
    · rw [hv, G_set _ _ _ _ (by omega), show ((lo.toNat : Nat) : Int) = lo by omega]
      by_cases h1 : j = lo
      · subst h1; rw [if_neg (by omega), if_pos rfl, if_pos (by omega)]
      · by_cases h2 : lo + 1 ≤ j ∧ j < lo + 1 + n
        · rw [if_pos h2, if_pos (by omega)]
        · rw [if_neg h2, if_neg h1, if_neg (by omega)]

theorem fill_conv (f g : List Int) (p : Int) (step : List Int → Int → Res (List Int)) (n : Int) (hf : 1 ≤ len f) (hg : 1 ≤ len g)
    (hn : n = len f + len g - 1)
    (hstep : ∀ h i, 0 ≤ i → i < len f + len g - 1 → step h i = (pyMod (C f g i) p >>= fun v => pyModify h i (fun _ => .ok v))) :
    List.foldlM (m := Res) step (List.replicate n.toNat 0) (pyRange 0 n) = List.mapM (m := Res) (fun a => pyMod a p) (conv f g) := by
  have hlen : n.toNat = f.length + g.length - 1 := by unfold len at *; omega
  have hcl := conv_length f g
  unfold len at hf hg
  by_cases hp : p = 0
  · subst hp
    rw [mods_zero _ (by omega)]
    unfold pyRange
    rw [Int.sub_zero, show n.toNat = (n.toNat - 1) + 1 by omega, range_cons, foldlM_cons, hstep _ 0 (by omega) (by unfold len; omega), mod_zero]
    rfl
  · rw [mods_ok hp]
    obtain ⟨h', run, hl, hv⟩ := fill_loop (fun i => Int.fmod (C f g i) p) step n.toNat (by
      intro h i hl h0 h1
      rw [hstep h i h0 (by unfold len; omega), mod_ok hp, ok_bind, modify_gen h i _ h0 (by unfold len; omega), ok_bind]) n.toNat 0
      (List.replicate n.toNat 0) (by omega) (by rw [List.length_replicate]) (by omega)
    unfold pyRange
    rw [Int.sub_zero, run]
    congr 1
    apply ext_G (by rw [hl, List.length_map, hcl, hlen])
    intro k hk
    rw [hv, if_pos (by omega)]
    unfold conv
    rw [List.map_map, G_map_range _ _ k (by omega)]
    rfl

section GfMul
variable {F : Type} [Flt F]

theorem gf_strip_head (E : Ext F) (a : Int) (t : List Int) (ha : ¬ (a = 0)) : Shared.gf_strip E (a :: t) = .ok (a :: t) := by
  have hl : ¬ (len (a :: t) = 0) := by have := len_nonneg t; rw [len_cons]; omega
  unfold Shared.gf_strip
  simp only [hl, pyGet_zero, ok_bind, pure_eq_ok]
  simp [ha]

theorem gf_mul_old (E : Ext F) (f g : List Int) (p : Int) (K : Unit) (hf : 1 ≤ len f) (hg : 1 ≤ len g) :
    Shared.gf_mul E f g p K = (List.mapM (m := Res) (fun a => pyMod a p) (conv f g) >>= fun r => Shared.gf_strip E r) := by
  unfold Shared.gf_mul Shared.gf_degree
  simp only [pure_eq_ok, bind_ok_right]
  rw [fill_conv f g p _ (len f - 1 + (len g - 1) + 1) hf hg (by omega) ?_]
  intro h i h0 h1
  have key := mul_inner f g i _ h0 h1 hf hg _ (fun c j => rfl) (show min i (len f - 1) + 1 = min (len f - 1) i + 1 by omega)
  exact (congrArg (fun r : Res Int => r >>= fun c => pyMod c p >>= fun v => pyModify h i (fun _ => .ok v)) key)

theorem gf_mul_dense_eq (E : Ext F) (f g : List Int) (p : Int) (K : Unit) : New._gf_mul_dense E f g p K = Shared.gf_mul E f g p K := by
  unfold New._gf_mul_dense
  by_cases hc : ¬¬(len f = 0) ∨ ¬¬(len g = 0)
  · simp only [if_pos hc, pure_eq_ok, bind_ok_right]
  · have hf0 := len_nonneg f
    have hg0 := len_nonneg g
    have hf : 1 ≤ len f := by omega
    have hg : 1 ≤ len g := by omega
    have hf' : 1 ≤ f.length := by unfold len at hf; omega
    have hg' : 1 ≤ g.length := by unfold len at hg; omega
    rw [gf_mul_old E f g p K hf hg]
    have hcl := conv_length f g
    simp only [if_neg hc, conv_dense E f g hf' hg', conv_dense E g f hg' hf', conv_comm g f, ite_self, pure_eq_ok, bind_ok_right, ok_bind]
    generalize conv f g = c at hcl
    cases c with
    | nil => simp at hcl; omega
    | cons a t =>
      by_cases hp : p = 0
      · subst hp; rw [mods_zero _ (by rw [List.length_cons]; omega)]; rfl
      · rw [mods_ok hp, List.map_cons, ok_bind, ok_bind, pyGet_zero, ok_bind]
        by_cases ha : Int.fmod a p = 0
        · rw [if_neg (fun h => h ha)]
        · rw [if_pos ha, gf_strip_head E _ _ ha]

end GfMul

/-! Long division. -/

theorem S_neg (T : Int → Int) (n : Nat) : ∀ a : Int, S (fun j => -(T j)) a n = -(S T a n) := by
  induction n with
  | zero => intro a; rfl
  | succ n ih => intro a; rw [S_succ, S_succ, ih]; omega

theorem S_move {T U : Int → Int} (d : Int) (h : ∀ j, T j = U (j + d)) (n : Nat) : ∀ a : Int, S T a n = S U (a + d) n := by
  induction n with
  | zero => intro a; rfl
  | succ n ih => intro a; rw [S_succ, S_succ, h a, ih, show a + 1 + d = a + d + 1 by omega]

/-- What the first `n` rows take away at place `j`. -/
def Z (g h : List Int) (n j : Int) : Int := S (fun t => G h t * G g (j - t)) 0 n.toNat

theorem Z_congr {g h h' : List Int} {n : Int} (e : ∀ t, 0 ≤ t → t < n → G h t = G h' t) (j : Int) : Z g h n j = Z g h' n j := by
  unfold Z
  apply S_congr
  intro t h0 h1
  show G h t * G g (j - t) = G h' t * G g (j - t)
  rw [e t h0 (by omega)]

theorem Z_succ (g h : List Int) (n j : Int) (hn : 0 ≤ n) : Z g h (n + 1) j = Z g h n j + G h n * G g (j - n) := by
  unfold Z
  rw [show (n + 1).toNat = n.toNat + 1 by omega, S_snoc, show (0 : Int) + (n.toNat : Int) = n by omega]

def odStep (g : List Int) (df dg inv p : Int) (h : List Int) (i : Int) : Res (List Int) :=
  pyGet h i >>= fun c0 =>
    List.foldlM (m := Res) (fun c j => pyGet h (i + j - dg) >>= fun u => pyGet g (dg - j) >>= fun v => .ok (c - u * v)) c0
      (pyRange (max 0 (dg - i)) (min (df - i) (dg - 1) + 1)) >>= fun c =>
    pyMod (if i ≤ df - dg then c * inv else c) p >>= fun v => pyModify h i (fun _ => .ok v)

theorem od_inner (g h : List Int) (L i : Int) (hg : 1 ≤ len g) (hL : len g ≤ L) (hh : len h = L) (h0 : 0 ≤ i) (h1 : i < L) :
    List.foldlM (m := Res) (fun c j => pyGet h (i + j - (len g - 1)) >>= fun u => pyGet g (len g - 1 - j) >>= fun v => .ok (c - u * v)) (G h i)
      (pyRange (max 0 (len g - 1 - i)) (min (L - 1 - i) (len g - 1 - 1) + 1)) = .ok (G h i - Z g h (min i (L - len g + 1)) i) := by
  rw [sum_range (fun j => -(G h (i + j - (len g - 1)) * G g (len g - 1 - j))) _ _ _ _ (by
    intro c j a b
    show (pyGet h (i + j - (len g - 1)) >>= fun u => pyGet g (len g - 1 - j) >>= fun v => Except.ok (c - u * v)) = _
    rw [pyGet_G h _ (by omega) (by omega), ok_bind, pyGet_G g _ (by omega) (by omega), ok_bind, Int.sub_eq_add_neg])]
  congr 1
  rw [S_neg, S_move (U := fun t => G h t * G g (i - t)) (i - (len g - 1)) (fun j => by
    show G h (i + j - (len g - 1)) * G g (len g - 1 - j) = G h (j + (i - (len g - 1))) * G g (i - (j + (i - (len g - 1))))
    rw [show j + (i - (len g - 1)) = i + j - (len g - 1) by omega, show i - (i + j - (len g - 1)) = len g - 1 - j by omega])]
  unfold Z
  have a1 : 0 ≤ max 0 (len g - 1 - i) + (i - (len g - 1)) := by omega
  have a2 : max 0 (len g - 1 - i) + (i - (len g - 1)) ≤ min i (L - len g + 1) := by omega
  have a3 : min (L - 1 - i) (len g - 1 - 1) + 1 - max 0 (len g - 1 - i) = min i (L - len g + 1) - (max 0 (len g - 1 - i) + (i - (len g - 1))) := by omega
  have a4 : max 0 (len g - 1 - i) + (i - (len g - 1)) = 0 ∨ max 0 (len g - 1 - i) + (i - (len g - 1)) = i - (len g - 1) := by omega
  rw [a3]
  generalize max 0 (len g - 1 - i) + (i - (len g - 1)) = lo at *
  generalize min i (L - len g + 1) = m at *
  rw [show m.toNat = lo.toNat + (m - lo).toNat by omega, S_split, S_none lo.toNat 0 (fun t b1 b2 => by
      show G h t * G g (i - t) = 0
      rw [G_big g _ (by omega), Int.mul_zero]), show (0 : Int) + (lo.toNat : Int) = lo by omega]
  omega

theorem od_step (g h : List Int) (L inv p i : Int) (hg : 1 ≤ len g) (hL : len g ≤ L) (hh : len h = L) (h0 : 0 ≤ i) (h1 : i < L) :
    odStep g (L - 1) (len g - 1) inv p h i =
      (pyMod (if i ≤ L - 1 - (len g - 1) then (G h i - Z g h (min i (L - len g + 1)) i) * inv else G h i - Z g h (min i (L - len g + 1)) i) p >>=
        fun y => .ok (h.set i.toNat y)) := by
  unfold odStep
  rw [pyGet_G h i h0 (by omega), ok_bind, od_inner g h L i hg hL hh h0 h1, ok_bind]
  apply bind_congr_right
  intro v _
  show pyModify h i (fun _ => .ok v) = .ok (h.set i.toNat v)
  rw [modify_gen h i _ h0 (by omega), ok_bind]

def elInner (q : Int) (st : List Int × Int) (b : Int) : Res (List Int × Int) :=
  pyModify st.1 st.2 (fun _ => pyGet st.1 st.2 >>= fun u => .ok (u - q * b)) >>= fun h => .ok (h, st.2 + 1)

def elStep (tail : List Int) (inv p : Int) (st : List Int × Int) (_ : Int) : Res (List Int × Int) :=
  pyGet st.1 st.2 >>= fun u => pyMod (u * inv) p >>= fun q => pyModify st.1 st.2 (fun _ => .ok q) >>= fun h =>
    (if ¬ (q = 0) then List.foldlM (m := Res) (elInner q) (h, st.2 + 1) tail >>= fun s => .ok s.1 else .ok h) >>= fun h => .ok (h, st.2 + 1)

theorem el_step (g h : List Int) (inv p i x : Int) (hp : ¬ (p = 0)) (hg : 1 ≤ len g) (h0 : 0 ≤ i) (h1 : i + len g ≤ len h) :
    ∃ h', elStep (g.drop 1) inv p (h, i) x = .ok (h', i + 1) ∧ h'.length = h.length ∧ (∀ j, j < i → G h' j = G h j) ∧
      G h' i = Int.fmod (G h i * inv) p ∧ ∀ j, i < j → G h' j = G h j - Int.fmod (G h i * inv) p * G g (j - i) := by
  have hi : i.toNat < h.length := by unfold len at *; omega
  have ei : ((i.toNat : Nat) : Int) = i := by omega
  cases g with
  | nil => rw [len_nil] at hg; omega
  | cons a t =>
    rw [len_cons] at h1
    have ht := len_nonneg t
    unfold elStep
    rw [show (a :: t).drop 1 = t from rfl]
    simp only [pyGet_G h i h0 (by omega), ok_bind, mod_ok hp, modify_gen h i _ h0 (by omega)]
    generalize Int.fmod (G h i * inv) p = q
    by_cases hq : q = 0
    · subst hq
      refine ⟨h.set i.toNat 0, by simp, List.length_set, fun j hj => ?_, ?_, fun j hj => ?_⟩
      · rw [G_set _ _ _ _ hi, if_neg (by omega)]
      · rw [G_set _ _ _ _ hi, if_pos (by omega)]
      · rw [G_set _ _ _ _ hi, if_neg (by omega), Int.zero_mul, Int.sub_zero]
    · obtain ⟨h', k', run, hl, hv⟩ := row (fun h k => (h, k)) (-q) (elInner q) (by
        intro h k b h0 h1
        unfold elInner
        simp only [modify_sub h k _ h0 h1, ok_bind]
        rw [Int.neg_mul, ← Int.sub_eq_add_neg]) t (h.set i.toNat q) (i + 1) (by omega)
        (by unfold len at *; rw [List.length_set]; omega)
      have run' : List.foldlM (m := Res) (elInner q) (h.set i.toNat q, i + 1) t = .ok (h', k') := run
      refine ⟨h', ?_, by rw [hl, List.length_set], fun j hj => ?_, ?_, fun j hj => ?_⟩
      · rw [if_pos hq, run']; rfl
      · rw [hv, G_set _ _ _ _ hi, if_neg (by omega), G_neg t _ (by omega), Int.mul_zero, Int.add_zero]
      · rw [hv, G_set _ _ _ _ hi, if_pos (by omega), G_neg t _ (by omega), Int.mul_zero, Int.add_zero]
      · rw [hv, G_set _ _ _ _ hi, if_neg (by omega), G_cons_ne (by omega), show j - (i + 1) = j - i - 1 by omega, Int.neg_mul]
        omega

/-- How the two divisions stand after `i` rows. -/
structure Rel (f g : List Int) (i : Int) (ho hn : List Int) : Prop where
  lo : len ho = len f
  ln : len hn = len f
  same : ∀ j, j < i → G ho j = G hn j
  old : ∀ j, i ≤ j → G ho j = G f j
  new : ∀ j, i ≤ j → G hn j = G f j - Z g hn i j

theorem phase1 (f g : List Int) (inv p : Int) (hp : ¬ (p = 0)) (hg : 1 ≤ len g) (hL : len g ≤ len f) (n : Nat) :
    ∀ (xs : List Int) (i : Int) (ho hn : List Int), xs.length = n → 0 ≤ i → i + n ≤ len f - len g + 1 → Rel f g i ho hn →
      ∃ ho' hn' i', List.foldlM (m := Res) (odStep g (len f - 1) (len g - 1) inv p) ho ((List.range n).map fun k : Nat => i + (k : Int)) = .ok ho' ∧
        List.foldlM (m := Res) (elStep (g.drop 1) inv p) (hn, i) xs = .ok (hn', i') ∧ Rel f g (i + n) ho' hn' := by
  induction n with
  | zero =>
    intro xs i ho hn hx _ _ hr
    cases xs with
    | nil => exact ⟨ho, hn, i, rfl, rfl, by rw [show i + ((0 : Nat) : Int) = i by omega]; exact hr⟩
    | cons x xs => simp at hx
  | succ n ih =>
    intro xs i ho hn hx h0 hi hr
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      obtain ⟨hn1, run1, hl1, low1, mid1, high1⟩ := el_step g hn inv p i x hp hg h0 (by rw [hr.ln]; omega)
      have hln1 : len hn1 = len f := by have := hr.ln; unfold len at *; omega
      have hzc : ∀ j, Z g hn1 i j = Z g hn i j := fun j => Z_congr (fun t _ ht => low1 t ht) j
      have hval : G ho i - Z g ho (min i (len f - len g + 1)) i = G hn i := by
        rw [show min i (len f - len g + 1) = i by omega, Z_congr (h' := hn) (fun t _ ht => hr.same t ht), hr.old i (Int.le_refl i), hr.new i (Int.le_refl i)]
      have hiL : i.toNat < ho.length := by have := hr.lo; unfold len at *; omega
      have run0 : odStep g (len f - 1) (len g - 1) inv p ho i = .ok (ho.set i.toNat (Int.fmod (G hn i * inv) p)) := by
        rw [od_step g ho (len f) inv p i hg hL hr.lo h0 (by omega), if_pos (by omega), hval, mod_ok hp, ok_bind]
      have hr1 : Rel f g (i + 1) (ho.set i.toNat (Int.fmod (G hn i * inv) p)) hn1 := by
        refine ⟨by have := hr.lo; unfold len at *; rw [List.length_set]; exact this, hln1, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
        · rw [G_set _ _ _ _ hiL]
          by_cases e : j = i
          · rw [if_pos (by omega), e, mid1]
          · rw [if_neg (by omega), low1 j (by omega), hr.same j (by omega)]
        · rw [G_set _ _ _ _ hiL, if_neg (by omega), hr.old j (by omega)]
        · rw [high1 j (by omega), Z_succ g hn1 i j h0, hzc, mid1, hr.new j (by omega)]; omega
      obtain ⟨ho', hn', i', r1, r2, r3⟩ := ih xs (i + 1) _ hn1 (by simpa using hx) (by omega) (by omega) hr1
      refine ⟨ho', hn', i', ?_, ?_, ?_⟩
      · rw [range_cons, foldlM_cons, run0, ok_bind, r1]
      · rw [foldlM_cons, run1, ok_bind, r2]
      · rw [show i + ((n + 1 : Nat) : Int) = i + 1 + (n : Int) by omega]; exact r3

theorem phase2 (f g hn : List Int) (inv p : Int) (hp : ¬ (p = 0)) (hg : 1 ≤ len g) (hL : len g ≤ len f)
    (hv : ∀ j, len f - len g + 1 ≤ j → G hn j = G f j - Z g hn (len f - len g + 1) j) (n : Nat) :
    ∀ (i : Int) (ho : List Int), len f - len g + 1 ≤ i → i + n = len f → len ho = len f →
      (∀ j, j < len f - len g + 1 → G ho j = G hn j) → (∀ j, i ≤ j → G ho j = G f j) →
      ∃ ho', List.foldlM (m := Res) (odStep g (len f - 1) (len g - 1) inv p) ho ((List.range n).map fun k : Nat => i + (k : Int)) = .ok ho' ∧
        len ho' = len f ∧ (∀ j, j < i → G ho' j = G ho j) ∧ ∀ j, i ≤ j → j < len f → G ho' j = Int.fmod (G hn j) p := by
  induction n with
  | zero => intro i ho _ hi hl _ _; exact ⟨ho, rfl, hl, fun _ _ => rfl, fun j h1 h2 => by omega⟩
  | succ n ih =>
    intro i ho hM hi hl hs ho1
    have hiL : i.toNat < ho.length := by unfold len at *; omega
    have hval : G ho i - Z g ho (min i (len f - len g + 1)) i = G hn i := by
      rw [show min i (len f - len g + 1) = len f - len g + 1 by omega, Z_congr (h' := hn) (fun t _ ht => hs t ht), ho1 i (Int.le_refl i), hv i hM]
    have run0 : odStep g (len f - 1) (len g - 1) inv p ho i = .ok (ho.set i.toNat (Int.fmod (G hn i) p)) := by
      rw [od_step g ho (len f) inv p i hg hL hl (by omega) (by omega), if_neg (by omega), hval, mod_ok hp, ok_bind]
    have gs : ∀ j, G (ho.set i.toNat (Int.fmod (G hn i) p)) j = if j = i then Int.fmod (G hn i) p else G ho j := fun j => by
      rw [G_set _ _ _ _ hiL, show ((i.toNat : Nat) : Int) = i by omega]
    obtain ⟨ho', run, hl', lo', hi'⟩ := ih (i + 1) (ho.set i.toNat (Int.fmod (G hn i) p)) (by omega) (by omega)
      (by unfold len at *; rw [List.length_set]; exact hl) (fun j hj => by rw [gs, if_neg (by omega), hs j hj])
      (fun j hj => by rw [gs, if_neg (by omega), ho1 j (by omega)])
    refine ⟨ho', ?_, hl', fun j hj => ?_, fun j h1 h2 => ?_⟩
    · rw [range_cons, foldlM_cons, run0, ok_bind, run]
    · rw [lo' j (by omega), gs, if_neg (by omega)]
    · by_cases e : j = i
      · rw [e, lo' i (by omega), gs, if_pos rfl]
      · exact hi' j (by omega) h2

theorem range_append (b : Nat) (a : Nat) : ∀ lo : Int, ((List.range (a + b)).map fun k : Nat => lo + (k : Int)) =
    ((List.range a).map fun k : Nat => lo + (k : Int)) ++ (List.range b).map fun k : Nat => (lo + a) + (k : Int) := by
  induction a with
  | zero =>
    intro lo
    rw [Nat.zero_add, show lo + ((0 : Nat) : Int) = lo by omega]; rfl
  | succ a ih =>
    intro lo
    rw [show a + 1 + b = (a + b) + 1 by omega, range_cons, range_cons, ih, List.cons_append,
      show lo + 1 + (a : Int) = lo + ((a + 1 : Nat) : Int) by omega]

theorem foldlM_app {α σ : Type} (f : σ → α → Res σ) (xs ys : List α) : ∀ s : σ,
    List.foldlM (m := Res) f s (xs ++ ys) = (List.foldlM (m := Res) f s xs >>= fun s => List.foldlM (m := Res) f s ys) := by
  induction xs with
  | nil => intro s; rfl
  | cons x xs ih =>
    intro s
    rw [List.cons_append, foldlM_cons, foldlM_cons]
    cases f s x with
    | error e => rfl
    | ok s' => rw [ok_bind, ok_bind, ih]

theorem G_drop (h : List Int) : ∀ (n : Nat) (j : Int), 0 ≤ j → G (h.drop n) j = G h (j + n) := by
  induction h with
  | nil => intro n j _; rw [List.drop_nil]; rfl
  | cons a h ih =>
    intro n j hj
    cases n with
    | zero => rw [List.drop_zero, show j + ((0 : Nat) : Int) = j by omega]
    | succ n => rw [List.drop_succ_cons, ih n j hj, G_cons_ne (by omega), show j + ((n + 1 : Nat) : Int) - 1 = j + (n : Int) by omega]

theorem G_take (h : List Int) : ∀ (n : Nat) (j : Int), j < n → G (h.take n) j = G h j := by
  induction h with
  | nil => intro n j _; rw [List.take_nil]
  | cons a h ih =>
    intro n j hj
    cases n with
    | zero => rw [G_neg _ j (by omega), G_neg _ j (by omega)]
    | succ n =>
      rw [List.take_succ_cons]
      by_cases e : j = 0
      · subst e; rw [G_cons_zero, G_cons_zero]
      · rw [G_cons_ne e, G_cons_ne e, ih n (j - 1) (by omega)]

theorem G_map (φ : Int → Int) (h : List Int) : ∀ j : Int, 0 ≤ j → j < len h → G (h.map φ) j = φ (G h j) := by
  induction h with
  | nil => intro j h0 h1; rw [len_nil] at h1; omega
  | cons a h ih =>
    intro j h0 h1
    rw [len_cons] at h1
    rw [List.map_cons]
    by_cases e : j = 0
    · subst e; rw [G_cons_zero, G_cons_zero]
    · rw [G_cons_ne e, G_cons_ne e, ih (j - 1) (by omega) (by omega)]

theorem slice_to (f : List Int) (i : Int) (h : 0 ≤ i) : pySlice f none (some i) = f.take i.toNat := by
  unfold pySlice pyBound
  simp only [if_pos h, List.drop_zero]
  rcases Nat.le_total i.toNat f.length with h' | h'
  · rw [Nat.min_eq_left h']
  · rw [Nat.min_eq_right h', List.take_of_length_le (Nat.le_refl _), List.take_of_length_le h']

/-- The original's division loop against row by row elimination. -/
theorem division (f g : List Int) (inv p : Int) (hg : 1 ≤ len g) (hL : len g ≤ len f) {β : Type} (k : List Int → List Int → Res β) :
    (List.foldlM (m := Res) (odStep g (len f - 1) (len g - 1) inv p) f (pyRange 0 (len f - 1 + 1)) >>= fun h =>
      k (pySlice h none (some (len f - len g + 1))) (pySlice h (some (len f - len g + 1)) none)) =
    (List.foldlM (m := Res) (elStep (pySlice g (some 1) none) inv p) (f, 0) (pyRange 0 (len f - len g + 1)) >>= fun st =>
      List.mapM (m := Res) (fun a => pyMod a p) (pySlice st.1 (some (len f - len g + 1)) none) >>= fun r =>
      k (pySlice st.1 none (some (len f - len g + 1))) r) := by
  have hrem : 0 ≤ len g - 1 := by omega
  rw [slice_from g 1 (by omega), show (1 : Int).toNat = 1 from rfl]
  by_cases hp : p = 0
  · subst hp
    unfold pyRange
    rw [Int.sub_zero, Int.sub_zero, show (len f - 1 + 1).toNat = ((len f).toNat - 1) + 1 by omega,
      show (len f - len g + 1).toNat = ((len f - len g).toNat) + 1 by omega, range_cons, range_cons, foldlM_cons, foldlM_cons,
      od_step g f (len f) inv 0 0 hg hL rfl (by omega) (by omega), mod_zero]
    have e : elStep (g.drop 1) inv 0 (f, 0) 0 = .error .zeroDiv := by
      unfold elStep
      simp only [pyGet_G f 0 (by omega) (by omega), ok_bind, mod_zero, error_bind]
    rw [e]; rfl
  · have hr0 : Rel f g 0 f f := ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun j _ => by
      show G f j = G f j - S _ 0 0
      rw [S_zero', Int.sub_zero]⟩
    have hk : ((len f - len g + 1).toNat : Int) = len f - len g + 1 := by omega
    obtain ⟨ho, hn, i', r1, r2, r3⟩ := phase1 f g inv p hp hg hL (len f - len g + 1).toNat (pyRange 0 (len f - len g + 1)) 0 f f
      (by unfold pyRange; simp) (by omega) (by omega) hr0
    rw [Int.zero_add, hk] at r3
    obtain ⟨ho', r4, hl4, lo4, hi4⟩ := phase2 f g hn inv p hp hg hL r3.new (len g - 1).toNat (len f - len g + 1) ho (by omega) (by omega)
      r3.lo r3.same r3.old
    have run : List.foldlM (m := Res) (odStep g (len f - 1) (len g - 1) inv p) f (pyRange 0 (len f - 1 + 1)) = .ok ho' := by
      unfold pyRange
      rw [show (len f - 1 + 1 - 0).toNat = (len f - len g + 1).toNat + (len g - 1).toNat by omega, range_append, foldlM_app, r1, ok_bind,
        Int.zero_add, hk, r4]
    rw [run, r2, ok_bind, ok_bind, mods_ok hp, ok_bind]
    have hln := r3.ln
    have e1 : pySlice ho' none (some (len f - len g + 1)) = pySlice hn none (some (len f - len g + 1)) := by
      rw [slice_to _ _ (by omega), slice_to _ _ (by omega)]
      apply ext_G (by rw [List.length_take, List.length_take]; unfold len at *; omega)
      intro j hj
      rw [List.length_take] at hj
      rw [G_take _ _ _ (by omega), G_take _ _ _ (by omega), lo4 _ (by omega), r3.same _ (by omega)]
    have e2 : pySlice ho' (some (len f - len g + 1)) none = (pySlice hn (some (len f - len g + 1)) none).map fun a => Int.fmod a p := by
      rw [slice_from _ _ (by omega), slice_from _ _ (by omega)]
      apply ext_G (by rw [List.length_map, List.length_drop, List.length_drop]; unfold len at *; omega)
      intro j hj
      rw [List.length_drop] at hj
      have hll : len (hn.drop (len f - len g + 1).toNat) = len hn - (len f - len g + 1) := by unfold len at *; rw [List.length_drop]; omega
      rw [G_map _ _ _ (by omega) (by rw [hll]; unfold len at *; omega), G_drop _ _ _ (by omega), G_drop _ _ _ (by omega),
        hi4 _ (by omega) (by unfold len at *; omega)]
    simp only [e1, e2]

section GfDiv
variable {F : Type} [Flt F]

theorem gf_div_eq (E : Ext F) (f g : List Int) (p : Int) (K : Unit) (hg : 1 ≤ len g) (hL : len g ≤ len f) :
    Shared.gf_div E f g p K = (E.ring_invert (G g 0) p >>= fun inv => New._gf_eliminate E f g inv p >>= fun h =>
      List.mapM (m := Res) (fun a => pyMod a p) (pySlice h (some (len f - len g + 1)) none) >>= fun r =>
      Shared.gf_strip E r >>= fun R => .ok (pySlice h none (some (len f - len g + 1)), R)) := by
  have hg0 : ¬ (len g = 0) := by omega
  have hlt : ¬ (len f - 1 < len g - 1) := by omega
  have ek : len f - 1 - (len g - 1) + 1 = len f - len g + 1 := by omega
  unfold Shared.gf_div Shared.gf_degree New._gf_eliminate
  simp only [if_neg (fun h : ¬¬(len g = 0) => h hg0), if_neg hlt, pyGet_G g 0 (by omega) (by omega), ok_bind, pure_eq_ok, bind_ok_right, ek]
  cases E.ring_invert (G g 0) p with
  | error e => rfl
  | ok inv =>
    have key := division f g inv p hg hL (fun Q r => Shared.gf_strip E r >>= fun R => (.ok (Q, R) : Res (List Int × List Int)))
    simp only [ok_bind]
    refine Eq.trans key ?_
    show _ = ((List.foldlM (m := Res) (elStep (pySlice g (some 1) none) inv p) (f, 0) (pyRange 0 (len f - len g + 1)) >>= fun st => .ok st.1) >>= _)
    cases List.foldlM (m := Res) (elStep (pySlice g (some 1) none) inv p) (f, 0) (pyRange 0 (len f - len g + 1)) with
    | error e => rfl
    | ok st => rfl

end GfDiv

section GfGcdex
variable {F : Type} [Flt F]

def blk (E : Ext F) (p : Int) (K : Unit) (lead lead_inv : Int) (r0 r1 : List Int) : NL.Res (Int × Int × List Int × List Int) := do
  let k : Int := (((NL.len r0) - (NL.len r1)) + (1 : Int))
  if (¬((NL.len r1) = (0 : Int))) ∧ ((0 : Int) < k) then do
      let u'9 ← NL.pyGet r1 (0 : Int)
      let st'12 ← (if ¬(u'9 = lead) then do
          let u'10 ← NL.pyGet r1 (0 : Int)
          let lead : Int := u'10
          let u'11 ← E.ring_invert lead p
          let lead_inv : Int := u'11
          pure (lead, lead_inv)
        else do
          pure (lead, lead_inv))
      let lead := st'12.1
      let lead_inv := st'12.2
      let u'13 ← New._gf_eliminate E r0 r1 lead_inv p
      let h : (List Int) := u'13
      let Q : (List Int) := (NL.pySlice h (none : (Option Int)) (some k))
      let u'15 ← List.mapM (m := NL.Res) (fun a => (do
        let u'14 ← NL.pyMod a p
        pure u'14)) (NL.pySlice h (some k) (none : (Option Int)))
      let u'16 ← Shared.gf_strip E u'15
      let R : (List Int) := u'16
      pure (lead, lead_inv, Q, R)
    else do
      let u'17 ← Shared.gf_div E r0 r1 p K
      let tup'3 : ((List Int) × (List Int)) := u'17
      let Q : (List Int) := tup'3.1
      let R : (List Int) := tup'3.2
      pure (lead, lead_inv, Q, R)

def newRest (E : Ext F) (p : Int) (K : Unit) (r0 r1 s0 s1 t0 t1 : List Int) (st'18 : Int × Int × List Int × List Int) : NL.Res (NL.Step (Int × Int × List Int × List Int × List Int × List Int × List Int × List Int) Empty) := do
  let lead := st'18.1
  let lead_inv := st'18.2.1
  let Q := st'18.2.2.1
  let R := st'18.2.2.2
  if ¬(¬((NL.len R) = (0 : Int))) then do
    pure (.stop (lead, lead_inv, r0, r1, s0, s1, t0, t1))
  else do
    let u'19 ← NL.pyGet R (0 : Int)
    let lc : Int := u'19
    let u'20 ← E.ring_invert lc p
    let inv : Int := u'20
    let r0 : (List Int) := r1
    let st'22 ← (if lc = (1 : Int) then do
        let r1 : (List Int) := R
        pure (r1)
      else do
        let u'21 ← Shared.gf_mul_ground E R inv p K
        let r1 : (List Int) := u'21
        pure (r1))
    let r1 := st'22
    let u'23 ← New._gf_mul_dense E s1 Q p K
    let u'24 ← Shared.gf_sub E s0 u'23 p K
    let s : (List Int) := u'24
    let u'25 ← New._gf_mul_dense E t1 Q p K
    let u'26 ← Shared.gf_sub E t0 u'25 p K
    let t : (List Int) := u'26
    let s0 : (List Int) := s1
    let u'27 ← Shared.gf_mul_ground E s inv p K
    let s1 : (List Int) := u'27
    let t0 : (List Int) := t1
    let u'28 ← Shared.gf_mul_ground E t inv p K
    let t1 : (List Int) := u'28
    pure (.next (lead, lead_inv, r0, r1, s0, s1, t0, t1))

def oldRest (E : Ext F) (p : Int) (K : Unit) (r1 r0 s1 s0 t1 t0 : List Int) (u'9 : List Int × List Int) : NL.Res (NL.Step (List Int × List Int × List Int × List Int × List Int × List Int) Empty) := do
  let tup'3 : ((List Int) × (List Int)) := u'9
  let Q : (List Int) := tup'3.1
  let R : (List Int) := tup'3.2
  if ¬(¬((NL.len R) = (0 : Int))) then do
    pure (.stop (r1, r0, s1, s0, t1, t0))
  else do
    let u'10 ← Shared.gf_monic E R p K
    let tup'4 : ((Int × (List Int)) × (List Int)) := (u'10, r1)
    let tup'5 : (Int × (List Int)) := tup'4.1
    let lc : Int := tup'5.1
    let r1 : (List Int) := tup'5.2
    let r0 : (List Int) := tup'4.2
    let u'11 ← E.ring_invert lc p
    let inv : Int := u'11
    let u'12 ← Old.gf_sub_mul E s0 s1 Q p K
    let s : (List Int) := u'12
    let u'13 ← Old.gf_sub_mul E t0 t1 Q p K
    let t : (List Int) := u'13
    let u'14 ← Shared.gf_mul_ground E s inv p K
    let tup'6 : ((List Int) × (List Int)) := (u'14, s1)
    let s1 : (List Int) := tup'6.1
    let s0 : (List Int) := tup'6.2
    let u'15 ← Shared.gf_mul_ground E t inv p K
    let tup'7 : ((List Int) × (List Int)) := (u'15, t1)
    let t1 : (List Int) := tup'7.1
    let t0 : (List Int) := tup'7.2
    pure (.next (r1, r0, s1, s0, t1, t0))

def newStep (E : Ext F) (p : Int) (K : Unit) (st'7 : Int × Int × List Int × List Int × List Int × List Int × List Int × List Int) : NL.Res (NL.Step (Int × Int × List Int × List Int × List Int × List Int × List Int × List Int) Empty) := do
  let lead := st'7.1
  let lead_inv := st'7.2.1
  let r0 := st'7.2.2.1
  let r1 := st'7.2.2.2.1
  let s0 := st'7.2.2.2.2.1
  let s1 := st'7.2.2.2.2.2.1
  let t0 := st'7.2.2.2.2.2.2.1
  let t1 := st'7.2.2.2.2.2.2.2
  let k : Int := (((NL.len r0) - (NL.len r1)) + (1 : Int))
  let st'18 ← (if (¬((NL.len r1) = (0 : Int))) ∧ ((0 : Int) < k) then do
      let u'9 ← NL.pyGet r1 (0 : Int)
      let st'12 ← (if ¬(u'9 = lead) then do
          let u'10 ← NL.pyGet r1 (0 : Int)
          let lead : Int := u'10
          let u'11 ← E.ring_invert lead p
          let lead_inv : Int := u'11
          pure (lead, lead_inv)
        else do
          pure (lead, lead_inv))
      let lead := st'12.1
      let lead_inv := st'12.2
      let u'13 ← New._gf_eliminate E r0 r1 lead_inv p
      let h : (List Int) := u'13
      let Q : (List Int) := (NL.pySlice h (none : (Option Int)) (some k))
      let u'15 ← List.mapM (m := NL.Res) (fun a => (do
        let u'14 ← NL.pyMod a p
        pure u'14)) (NL.pySlice h (some k) (none : (Option Int)))
      let u'16 ← Shared.gf_strip E u'15
      let R : (List Int) := u'16
      pure (lead, lead_inv, Q, R)
    else do
      let u'17 ← Shared.gf_div E r0 r1 p K
      let tup'3 : ((List Int) × (List Int)) := u'17
      let Q : (List Int) := tup'3.1
      let R : (List Int) := tup'3.2
      pure (lead, lead_inv, Q, R))
  let lead := st'18.1
  let lead_inv := st'18.2.1
  let Q := st'18.2.2.1
  let R := st'18.2.2.2
  if ¬(¬((NL.len R) = (0 : Int))) then do
    pure (.stop (lead, lead_inv, r0, r1, s0, s1, t0, t1))
  else do
    let u'19 ← NL.pyGet R (0 : Int)
    let lc : Int := u'19
    let u'20 ← E.ring_invert lc p
    let inv : Int := u'20
    let r0 : (List Int) := r1
    let st'22 ← (if lc = (1 : Int) then do
        let r1 : (List Int) := R
        pure (r1)
      else do
        let u'21 ← Shared.gf_mul_ground E R inv p K
        let r1 : (List Int) := u'21
        pure (r1))
    let r1 := st'22
    let u'23 ← New._gf_mul_dense E s1 Q p K
    let u'24 ← Shared.gf_sub E s0 u'23 p K
    let s : (List Int) := u'24
    let u'25 ← New._gf_mul_dense E t1 Q p K
    let u'26 ← Shared.gf_sub E t0 u'25 p K
    let t : (List Int) := u'26
    let s0 : (List Int) := s1
    let u'27 ← Shared.gf_mul_ground E s inv p K
    let s1 : (List Int) := u'27
    let t0 : (List Int) := t1
    let u'28 ← Shared.gf_mul_ground E t inv p K
    let t1 : (List Int) := u'28
    pure (.next (lead, lead_inv, r0, r1, s0, s1, t0, t1))

def oldStep (E : Ext F) (p : Int) (K : Unit) (st'7 : List Int × List Int × List Int × List Int × List Int × List Int) : NL.Res (NL.Step (List Int × List Int × List Int × List Int × List Int × List Int) Empty) := do
  let r1 := st'7.1
  let r0 := st'7.2.1
  let s1 := st'7.2.2.1
  let s0 := st'7.2.2.2.1
  let t1 := st'7.2.2.2.2.1
  let t0 := st'7.2.2.2.2.2
  let u'9 ← Shared.gf_div E r0 r1 p K
  let tup'3 : ((List Int) × (List Int)) := u'9
  let Q : (List Int) := tup'3.1
  let R : (List Int) := tup'3.2
  if ¬(¬((NL.len R) = (0 : Int))) then do
    pure (.stop (r1, r0, s1, s0, t1, t0))
  else do
    let u'10 ← Shared.gf_monic E R p K
    let tup'4 : ((Int × (List Int)) × (List Int)) := (u'10, r1)
    let tup'5 : (Int × (List Int)) := tup'4.1
    let lc : Int := tup'5.1
    let r1 : (List Int) := tup'5.2
    let r0 : (List Int) := tup'4.2
    let u'11 ← E.ring_invert lc p
    let inv : Int := u'11
    let u'12 ← Old.gf_sub_mul E s0 s1 Q p K
    let s : (List Int) := u'12
    let u'13 ← Old.gf_sub_mul E t0 t1 Q p K
    let t : (List Int) := u'13
    let u'14 ← Shared.gf_mul_ground E s inv p K
    let tup'6 : ((List Int) × (List Int)) := (u'14, s1)
    let s1 : (List Int) := tup'6.1
    let s0 : (List Int) := tup'6.2
    let u'15 ← Shared.gf_mul_ground E t inv p K
    let tup'7 : ((List Int) × (List Int)) := (u'15, t1)
    let t1 : (List Int) := tup'7.1
    let t0 : (List Int) := tup'7.2
    pure (.next (r1, r0, s1, s0, t1, t0))

theorem blk_spec (E : Ext F) (p : Int) (K : Unit) (lead lead_inv : Int) (r0 r1 : List Int) (hinv : E.ring_invert lead p = .ok lead_inv) :
    (∃ e, blk E p K lead lead_inv r0 r1 = .error e ∧ Shared.gf_div E r0 r1 p K = .error e) ∨
    (∃ l li Q R, blk E p K lead lead_inv r0 r1 = .ok (l, li, Q, R) ∧ Shared.gf_div E r0 r1 p K = .ok (Q, R) ∧ E.ring_invert l p = .ok li) := by
  unfold blk
  by_cases hc : (¬ (len r1 = 0)) ∧ 0 < len r0 - len r1 + 1
  · have h0 := len_nonneg r1
    rw [gf_div_eq E r0 r1 p K (by omega) (by omega)]
    simp only [if_pos hc, pyGet_G r1 0 (by omega) (by omega), ok_bind, pure_eq_ok, bind_ok_right]
    by_cases hl : G r1 0 = lead
    · simp only [if_neg (fun h : ¬ (G r1 0 = lead) => h hl)]
      rw [hl, hinv]
      simp only [ok_bind]
      cases New._gf_eliminate E r0 r1 lead_inv p with
      | error e => exact .inl ⟨e, rfl, rfl⟩
      | ok h =>
        simp only [ok_bind]
        cases List.mapM (m := Res) (fun a => pyMod a p) (pySlice h (some (len r0 - len r1 + 1)) none) with
        | error e => exact .inl ⟨e, rfl, rfl⟩
        | ok r =>
          simp only [ok_bind]
          cases Shared.gf_strip E r with
          | error e => exact .inl ⟨e, rfl, rfl⟩
          | ok R => exact .inr ⟨lead, lead_inv, _, _, rfl, rfl, hinv⟩
    · simp only [if_pos hl]
      cases hi : E.ring_invert (G r1 0) p with
      | error e => exact .inl ⟨e, rfl, rfl⟩
      | ok inv =>
        simp only [ok_bind]
        cases New._gf_eliminate E r0 r1 inv p with
        | error e => exact .inl ⟨e, rfl, rfl⟩
        | ok h =>
          simp only [ok_bind]
          cases List.mapM (m := Res) (fun a => pyMod a p) (pySlice h (some (len r0 - len r1 + 1)) none) with
          | error e => exact .inl ⟨e, rfl, rfl⟩
          | ok r =>
            simp only [ok_bind]
            cases Shared.gf_strip E r with
            | error e => exact .inl ⟨e, rfl, rfl⟩
            | ok R => exact .inr ⟨G r1 0, inv, _, _, rfl, rfl, hi⟩
  · simp only [if_neg hc]
    cases Shared.gf_div E r0 r1 p K with
    | error e => exact .inl ⟨e, rfl, rfl⟩
    | ok q => exact .inr ⟨lead, lead_inv, q.1, q.2, rfl, rfl, hinv⟩

def SRel (E : Ext F) (p : Int) (s : Int × Int × List Int × List Int × List Int × List Int × List Int × List Int)
    (t : List Int × List Int × List Int × List Int × List Int × List Int) : Prop :=
  E.ring_invert s.1 p = .ok s.2.1 ∧
    t = (s.2.2.2.1, s.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.2.2, s.2.2.2.2.2.2.1)

theorem step_match (E : Ext F) (p : Int) (K : Unit) (s : Int × Int × List Int × List Int × List Int × List Int × List Int × List Int)
    (t : List Int × List Int × List Int × List Int × List Int × List Int) (h : SRel E p s t) :
    Match (SRel E p) (SRel E p) Eq (newStep E p K s) (oldStep E p K t) := by
  obtain ⟨lead, lead_inv, r0, r1, s0, s1, t0, t1⟩ := s
  obtain ⟨hinv, ht⟩ := h
  subst ht
  show Match (SRel E p) (SRel E p) Eq (blk E p K lead lead_inv r0 r1 >>= newRest E p K r0 r1 s0 s1 t0 t1)
    (Shared.gf_div E r0 r1 p K >>= oldRest E p K r1 r0 s1 s0 t1 t0)
  rcases blk_spec E p K lead lead_inv r0 r1 hinv with ⟨e, h1, h2⟩ | ⟨l, li, Q, R, h1, h2, h3⟩
  · rw [h1, h2]; exact .error
  · rw [h1, h2, ok_bind, ok_bind]
    unfold newRest oldRest
    have hR := len_nonneg R
    by_cases hR0 : len R = 0
    · simp only [if_pos (fun h : ¬ (len R = 0) => h hR0), pure_eq_ok]
      exact .stop ⟨h3, rfl⟩
    · unfold Shared.gf_monic Shared.gf_quo_ground Old.gf_sub_mul
      simp only [if_neg (fun h : ¬¬(len R = 0) => h hR0), pyGet_G R 0 (by omega) (by omega), gf_mul_dense_eq, pure_eq_ok, ok_bind]
      generalize G R 0 = lc
      have fin : ∀ (r1' : List Int) (inv : Int), Match (SRel E p) (SRel E p) Eq
          (Shared.gf_mul E s1 Q p K >>= fun a => Shared.gf_sub E s0 a p K >>= fun s => Shared.gf_mul E t1 Q p K >>= fun b =>
            Shared.gf_sub E t0 b p K >>= fun t => Shared.gf_mul_ground E s inv p K >>= fun s' => Shared.gf_mul_ground E t inv p K >>= fun t' =>
            (.ok (.next (l, li, r1, r1', s1, s', t1, t')) : Res (Step (Int × Int × List Int × List Int × List Int × List Int × List Int × List Int) Empty)))
          ((Shared.gf_mul E s1 Q p K >>= fun a => Shared.gf_sub E s0 a p K) >>= fun s => (Shared.gf_mul E t1 Q p K >>= fun b =>
            Shared.gf_sub E t0 b p K) >>= fun t => Shared.gf_mul_ground E s inv p K >>= fun s' => Shared.gf_mul_ground E t inv p K >>= fun t' =>
            (.ok (.next (r1', r1, s', s1, t', t1)) : Res (Step (List Int × List Int × List Int × List Int × List Int × List Int) Empty))) := by
        intro r1' inv
        cases Shared.gf_mul E s1 Q p K with
        | error e => exact .error
        | ok a =>
          simp only [ok_bind]
          cases Shared.gf_sub E s0 a p K with
          | error e => exact .error
          | ok s =>
            simp only [ok_bind]
            cases Shared.gf_mul E t1 Q p K with
            | error e => exact .error
            | ok b =>
              simp only [ok_bind]
              cases Shared.gf_sub E t0 b p K with
              | error e => exact .error
              | ok t =>
                simp only [ok_bind]
                cases Shared.gf_mul_ground E s inv p K with
                | error e => exact .error
                | ok s' =>
                  simp only [ok_bind]
                  cases Shared.gf_mul_ground E t inv p K with
                  | error e => exact .error
                  | ok t' => exact .next ⟨h3, rfl⟩
      by_cases h1 : lc = 1
      · simp only [if_pos h1, ok_bind]
        cases E.ring_invert lc p with
        | error e => exact .error
        | ok inv => simp only [ok_bind]; exact fin R inv
      · simp only [if_neg h1]
        cases hi : E.ring_invert lc p with
        | error e => exact .error
        | ok inv =>
          simp only [ok_bind]
          cases Shared.gf_mul_ground E R inv p K with
          | error e => exact .error
          | ok r1' => simp only [ok_bind, hi]; exact fin r1' inv

theorem loop_eq (E : Ext F) (p : Int) (K : Unit) (lead lead_inv : Int) (r0 r1 s0 s1 t0 t1 : List Int)
    (hinv : E.ring_invert lead p = .ok lead_inv) :
    (NL.whileStep (ρ := Empty) (newStep E p K) (lead, lead_inv, r0, r1, s0, s1, t0, t1) >>= fun st => match st with
      | .inl st => (.ok (st.2.2.2.2.2.1, st.2.2.2.2.2.2.2, st.2.2.2.1) : Res (List Int × List Int × List Int))
      | .inr r => nomatch r) =
    (NL.whileStep (ρ := Empty) (oldStep E p K) (r1, r0, s1, s0, t1, t0) >>= fun st => match st with
      | .inl st => .ok (st.2.2.1, st.2.2.2.2.1, st.1)
      | .inr r => nomatch r) := by
  rcases whileStep_rel (SRel E p) (SRel E p) (lead, lead_inv, r0, r1, s0, s1, t0, t1) (r1, r0, s1, s0, t1, t0) ⟨hinv, rfl⟩
    (fun s t h => step_match E p K s t h) with ⟨s', t', h1, h2, h3⟩ | ⟨r, _, _⟩ | ⟨e, h1, h2⟩
  · rw [h1, h2, h3.2]; rfl
  · exact nomatch r
  · rw [h1, h2]; rfl

end GfGcdex

theorem main : Prog.Statement := by
  intro F _ E f g p K
  unfold New.gf_gcdex Old.gf_gcdex
  by_cases h1 : ¬(¬ (len f = 0) ∨ ¬ (len g = 0))
  · simp only [if_pos h1]
  · simp only [if_neg h1]
    cases Shared.gf_monic E f p K with
    | error e => rfl
    | ok a =>
      simp only [ok_bind]
      cases Shared.gf_monic E g p K with
      | error e => rfl
      | ok b =>
        simp only [ok_bind]
        by_cases h2 : ¬¬(len f = 0)
        · simp only [if_pos h2]
        · simp only [if_neg h2]
          by_cases h3 : ¬¬(len g = 0)
          · simp only [if_pos h3]
          · simp only [if_neg h3]
            cases E.ring_invert a.1 p with
            | error e => rfl
            | ok u =>
              simp only [ok_bind]
              cases hi : E.ring_invert b.1 p with
              | error e => rfl
              | ok v =>
                simp only [ok_bind]
                exact loop_eq E p K b.1 v a.2 b.2 [u] [] [] [v] hi
