import NightLemma.Machine
import NightLemma.Lemmas
/-!
# Reusable lemmas for C++ and Java

For Java and unsigned C++, `grind` proves equations between sums and products by itself, because
wrapping integers are a ring. For signed C++, turn `cAdd` and the others into whole numbers with
`cAdd_ok_iff` and use `omega`.
-/
namespace NL

variable {α β γ σ τ ι : Type} [Machine α] [Machine β]

/-! ## Between fixed-size and whole numbers -/

theorem toInt_inj {a b : α} : Machine.toInt a = Machine.toInt b ↔ a = b :=
  ⟨fun h => by rw [← Machine.ofInt_toInt a, h, Machine.ofInt_toInt], fun h => by rw [h]⟩

@[simp] theorem conv_self (a : α) : (conv a : α) = a := Machine.ofInt_toInt a

theorem toInt_i32 (a : Int32) : Machine.toInt a = a.toInt := rfl
theorem toInt_i64 (a : Int64) : Machine.toInt a = a.toInt := rfl

theorem i32_bounds (a : Int32) : -2147483648 ≤ Machine.toInt a ∧ Machine.toInt a ≤ 2147483647 :=
  ⟨Machine.lo_le a, Machine.le_hi a⟩
theorem i64_bounds (a : Int64) : -9223372036854775808 ≤ Machine.toInt a ∧ Machine.toInt a ≤ 9223372036854775807 :=
  ⟨Machine.lo_le a, Machine.le_hi a⟩

/-- A Java `int` or C++ `int` always fits in 64 bits. -/
@[simp] theorem toInt_conv_i32_i64 (a : Int32) : Machine.toInt (conv a : Int64) = Machine.toInt a := by
  have := i32_bounds a
  exact Machine.toInt_ofInt (α := Int64) _ (by simp only [Machine.lo]; omega) (by simp only [Machine.hi]; omega)

/-! Wrapping sums that don't wrap. -/

theorem toInt_add_i32 {a b : Int32} (h1 : -2147483648 ≤ Machine.toInt a + Machine.toInt b) (h2 : Machine.toInt a + Machine.toInt b ≤ 2147483647) :
    Machine.toInt (a + b) = Machine.toInt a + Machine.toInt b := by
  simp only [toInt_i32] at *
  rw [Int32.toInt_add]
  exact Int.bmod_eq_of_le (by omega) (by omega)
theorem toInt_sub_i32 {a b : Int32} (h1 : -2147483648 ≤ Machine.toInt a - Machine.toInt b) (h2 : Machine.toInt a - Machine.toInt b ≤ 2147483647) :
    Machine.toInt (a - b) = Machine.toInt a - Machine.toInt b := by
  simp only [toInt_i32] at *
  rw [Int32.toInt_sub]
  exact Int.bmod_eq_of_le (by omega) (by omega)
theorem toInt_succ_i32 {a : Int32} (h : Machine.toInt a < 2147483647) : Machine.toInt (a + 1) = Machine.toInt a + 1 := by
  have := i32_bounds a
  exact toInt_add_i32 (b := 1) (by show _ ≤ _ + (1 : Int); omega) (by show _ + (1 : Int) ≤ _; omega)
theorem toInt_add_u64 {a b : UInt64} (h : Machine.toInt a + Machine.toInt b ≤ 18446744073709551615) :
    Machine.toInt (a + b) = Machine.toInt a + Machine.toInt b := by
  show ((a + b).toNat : Int) = (a.toNat : Int) + (b.toNat : Int)
  have h' : (a.toNat : Int) + (b.toNat : Int) ≤ 18446744073709551615 := h
  rw [UInt64.toNat_add]
  omega
theorem toInt_succ_u64 {a : UInt64} (h : Machine.toInt a < 18446744073709551615) : Machine.toInt (a + 1) = Machine.toInt a + 1 :=
  toInt_add_u64 (b := 1) (by show _ + (1 : Int) ≤ _; omega)

/-! ## Signed C++ arithmetic -/

theorem checked_ok_iff {z : Int} {c : α} :
    checked z = .ok c ↔ Machine.lo α ≤ z ∧ z ≤ Machine.hi α ∧ Machine.toInt c = z := by
  unfold checked
  constructor
  · intro h
    split at h
    · rename_i hz
      cases h
      exact ⟨hz.1, hz.2, Machine.toInt_ofInt z hz.1 hz.2⟩
    · cases h
  · rintro ⟨h1, h2, h3⟩
    rw [ite_eq_left ⟨h1, h2⟩, ← h3, Machine.ofInt_toInt]

theorem checked_error {z : Int} {e : Err} (h : checked (α := α) z = .error e) : e = .ub := by
  unfold checked at h
  split at h <;> cases h
  rfl

/-- What a signed C++ addition that worked says about the numbers. -/
theorem cAdd_ok_iff {a b c : α} : cAdd a b = .ok c ↔
    Machine.lo α ≤ Machine.toInt a + Machine.toInt b ∧ Machine.toInt a + Machine.toInt b ≤ Machine.hi α ∧
      Machine.toInt c = Machine.toInt a + Machine.toInt b := checked_ok_iff
theorem cSub_ok_iff {a b c : α} : cSub a b = .ok c ↔
    Machine.lo α ≤ Machine.toInt a - Machine.toInt b ∧ Machine.toInt a - Machine.toInt b ≤ Machine.hi α ∧
      Machine.toInt c = Machine.toInt a - Machine.toInt b := checked_ok_iff
theorem cMul_ok_iff {a b c : α} : cMul a b = .ok c ↔
    Machine.lo α ≤ Machine.toInt a * Machine.toInt b ∧ Machine.toInt a * Machine.toInt b ≤ Machine.hi α ∧
      Machine.toInt c = Machine.toInt a * Machine.toInt b := checked_ok_iff

/-- An `int` addition whose result fits, ready for `obtain ⟨c, hc, hv⟩`. -/
theorem cAdd_i32 {a b : Int32} (h1 : -2147483648 ≤ Machine.toInt a + Machine.toInt b) (h2 : Machine.toInt a + Machine.toInt b ≤ 2147483647) :
    ∃ c, cAdd a b = .ok c ∧ Machine.toInt c = Machine.toInt a + Machine.toInt b :=
  have h := Machine.toInt_ofInt (α := Int32) _ h1 h2
  ⟨_, cAdd_ok_iff.mpr ⟨h1, h2, h⟩, h⟩
theorem cSub_i32 {a b : Int32} (h1 : -2147483648 ≤ Machine.toInt a - Machine.toInt b) (h2 : Machine.toInt a - Machine.toInt b ≤ 2147483647) :
    ∃ c, cSub a b = .ok c ∧ Machine.toInt c = Machine.toInt a - Machine.toInt b :=
  have h := Machine.toInt_ofInt (α := Int32) _ h1 h2
  ⟨_, cSub_ok_iff.mpr ⟨h1, h2, h⟩, h⟩

/-! ## Counted loops -/

theorem mem_mRange_of {a b i : α} (h1 : Machine.toInt a ≤ Machine.toInt i) (h2 : Machine.toInt i < Machine.toInt b) : i ∈ mRange a b := by
  simp only [mRange, List.mem_map, List.mem_range]
  refine ⟨(Machine.toInt i - Machine.toInt a).toNat, by omega, ?_⟩
  have : Machine.toInt a + ((Machine.toInt i - Machine.toInt a).toNat : Int) = Machine.toInt i := by omega
  rw [this, Machine.ofInt_toInt]

theorem mem_mRange {a b i : α} (h : i ∈ mRange a b) : Machine.toInt a ≤ Machine.toInt i ∧ Machine.toInt i < Machine.toInt b := by
  simp only [mRange, List.mem_map, List.mem_range] at h
  obtain ⟨k, hk, rfl⟩ := h
  have h1 := Machine.lo_le a
  have h2 := Machine.le_hi b
  rw [Machine.toInt_ofInt _ (by omega) (by omega)]
  omega

theorem idx_eq_ok {e : Err} {xs : List γ} {k : Nat} (h : k < xs.length) : idx e xs (k : Int) = .ok xs[k] := by
  simp [idx, h]

theorem idx_error {e e' : Err} {xs : List γ} {i : Int} (h : idx e xs i = .error e') : e' = e := by
  unfold idx at h
  split at h
  · split at h <;> cases h; rfl
  · cases h; rfl

private theorem foldlM_range_from {σ' : Type} (get : Nat → Res σ') (g : σ → σ' → Res σ) (f : σ → γ → Res σ) (xs : List γ) (start : Nat) (s : σ)
    (h : ∀ k, ∀ hk : k < xs.length, ∀ s, (get (start + k) >>= g s) = f s xs[k]) :
    List.foldlM (m := Res) (fun s k => get k >>= g s) s (List.range' start xs.length) = List.foldlM (m := Res) f s xs := by
  induction xs generalizing start s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, List.range'_succ, foldlM_cons, foldlM_cons]
    have h0 := h 0 (by simp) s
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    rw [h0]
    apply bind_congr_right
    intro s' _
    apply ih
    intro k hk s
    have := h (k + 1) (by simp; omega) s
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

/--
`for (i = 0; i < n; i++) { ... xs[i] ... }` is a loop over the items, when `i` is used for nothing
else. `n` is the length, which fits in the type of `i`.
-/
theorem foldlM_indices (e : Err) (xs : List γ) (g : σ → γ → Res σ) (s : σ) (z n : α)
    (hz : Machine.toInt z = 0) (hn : Machine.toInt n = len xs) :
    List.foldlM (m := Res) (fun s i => idx e xs (Machine.toInt i) >>= fun x => g s x) s (mRange z n) =
      List.foldlM (m := Res) g s xs := by
  have hl : (Machine.toInt n - Machine.toInt z).toNat = xs.length := by simp [hz, hn, len]
  rw [mRange, hl, List.foldlM_map, List.range_eq_range']
  apply foldlM_range_from (fun k => idx e xs (Machine.toInt (Machine.ofInt (Machine.toInt z + (k : Int)) : α)))
  intro k hk s
  have h0 := Machine.lo_le z
  have h1 := Machine.le_hi n
  have h2 : (k : Int) < len xs := by simp [len]; omega
  rw [Machine.toInt_ofInt _ (by omega) (by omega)]
  have : Machine.toInt z + ((0 + k : Nat) : Int) = (k : Int) := by omega
  rw [this, idx_eq_ok hk]
  rfl

/-- The length of a list that fits, as the program sees it. -/
theorem toInt_len {xs : List γ} (h0 : Machine.lo α ≤ 0) (h : len xs ≤ Machine.hi α) :
    Machine.toInt (Machine.ofInt (len xs) : α) = len xs :=
  Machine.toInt_ofInt _ (Int.le_trans h0 (len_nonneg xs)) h

/-- Every error of a loop comes from one of its passes. -/
theorem foldlM_error {f : σ → γ → Res σ} (P : Err → Prop) (xs : List γ) (s : σ) {e : Err}
    (h : ∀ s, ∀ x ∈ xs, ∀ e, f s x = .error e → P e) (he : List.foldlM (m := Res) f s xs = .error e) : P e := by
  induction xs generalizing s with
  | nil => cases he
  | cons x xs ih =>
    rw [foldlM_cons] at he
    cases hx : f s x with
    | error e' => rw [hx] at he; cases he; exact h s x (by simp) _ hx
    | ok s' => rw [hx] at he; exact ih s' (fun s y hy => h s y (by simp [hy])) he

/-! ## Counted loops -/

theorem mRange_empty {a b : α} (h : Machine.toInt b ≤ Machine.toInt a) : mRange a b = [] := by
  have : (Machine.toInt b - Machine.toInt a).toNat = 0 := by omega
  simp [mRange, this]

/-- The last pass of a counted loop. -/
theorem mRange_snoc {a b b' : α} (h : Machine.toInt a ≤ Machine.toInt b) (hb : Machine.toInt b' = Machine.toInt b + 1) :
    mRange a b' = mRange a b ++ [b] := by
  have h1 : (Machine.toInt b' - Machine.toInt a).toNat = (Machine.toInt b - Machine.toInt a).toNat + 1 := by omega
  rw [mRange, h1, List.range_succ, List.map_append, ← mRange, List.map_cons, List.map_nil]
  have h2 : Machine.toInt a + (((Machine.toInt b - Machine.toInt a).toNat : Nat) : Int) = Machine.toInt b := by omega
  rw [h2, Machine.ofInt_toInt]

/-- The first pass of a counted loop. -/
theorem mRange_cons {a a' b : α} (h : Machine.toInt a < Machine.toInt b) (ha : Machine.toInt a' = Machine.toInt a + 1) :
    mRange a b = a :: mRange a' b := by
  have h1 : (Machine.toInt b - Machine.toInt a).toNat = (Machine.toInt b - Machine.toInt a').toNat + 1 := by omega
  rw [mRange, h1, List.range_succ_eq_map, List.map_cons, List.map_map, mRange]
  congr 1
  · simp [Machine.ofInt_toInt]
  · apply List.map_congr_left
    intro k _
    simp only [Function.comp, Nat.succ_eq_add_one]
    congr 1
    omega

theorem length_mRange (a b : α) : (mRange a b).length = (Machine.toInt b - Machine.toInt a).toNat := by simp [mRange]

theorem getElem_mRange {a b : α} {k : Nat} (h : k < (mRange a b).length) :
    Machine.toInt (mRange a b)[k] = Machine.toInt a + k := by
  have h1 := Machine.lo_le a
  have h2 := Machine.le_hi b
  rw [length_mRange] at h
  simp only [mRange, List.getElem_map, List.getElem_range]
  exact Machine.toInt_ofInt _ (by omega) (by omega)

/--
Something added up again from the start in every pass, against a running value. `o` is what a pass
does with it, such as adding it to a list. `next i` is how the program writes `i + 1`.
-/
theorem foldlM_running (g : σ → α → Res σ) (s0 : σ) (o : τ → α → σ → Res τ) (t0 : τ) (z n : α) (next : α → α)
    (hnext : ∀ i ∈ mRange z n, Machine.toInt (next i) = Machine.toInt i + 1) :
    List.foldlM (m := Res) (fun t i => List.foldlM (m := Res) g s0 (mRange z (next i)) >>= fun s => o t i s) t0 (mRange z n) =
      (List.foldlM (m := Res) (fun (st : σ × τ) i => g st.1 i >>= fun s => o st.2 i s >>= fun t => .ok (s, t)) (s0, t0) (mRange z n) >>=
        fun st => .ok st.2) := by
  have main : ∀ k : Nat, ∀ b : α, Machine.toInt b = Machine.toInt z + k → Machine.toInt b ≤ Machine.toInt n →
      List.foldlM (m := Res) (fun t i => List.foldlM (m := Res) g s0 (mRange z (next i)) >>= fun s => o t i s) t0 (mRange z b) =
        (List.foldlM (m := Res) (fun (st : σ × τ) i => g st.1 i >>= fun s => o st.2 i s >>= fun t => .ok (s, t)) (s0, t0) (mRange z b) >>=
          fun st => .ok st.2) ∧
      ∀ st, List.foldlM (m := Res) (fun (st : σ × τ) i => g st.1 i >>= fun s => o st.2 i s >>= fun t => .ok (s, t)) (s0, t0) (mRange z b) = .ok st →
        List.foldlM (m := Res) g s0 (mRange z b) = .ok st.1 := by
    intro k
    induction k with
    | zero =>
      intro b hb _
      rw [mRange_empty (by omega)]
      exact ⟨rfl, fun st h => by cases h; rfl⟩
    | succ k ih =>
      intro b hb hn
      have h1 := Machine.lo_le z
      have h2 := Machine.le_hi n
      have hc : Machine.toInt (Machine.ofInt (Machine.toInt z + k) : α) = Machine.toInt z + k := Machine.toInt_ofInt _ (by omega) (by omega)
      generalize (Machine.ofInt (Machine.toInt z + k) : α) = c at hc
      obtain ⟨ih1, ih2⟩ := ih c hc (by omega)
      have hs : mRange z b = mRange z c ++ [c] := mRange_snoc (by omega) (by omega)
      have hm : c ∈ mRange z n := by
        simp only [mRange, List.mem_map, List.mem_range]
        exact ⟨k, by omega, by rw [← hc, Machine.ofInt_toInt]⟩
      have hb' : next c = b := toInt_inj.mp (by rw [hnext c hm]; omega)
      rw [hs, List.foldlM_append, List.foldlM_append, List.foldlM_append, ih1]
      cases hr : List.foldlM (m := Res) (fun (st : σ × τ) i => g st.1 i >>= fun s => o st.2 i s >>= fun t => .ok (s, t)) (s0, t0) (mRange z c) with
      | error e => exact ⟨rfl, fun st h => by cases h⟩
      | ok st =>
        have hg := ih2 st hr
        simp only [ok_bind, foldlM_cons, foldlM_nil, bind_ok_right, hb', hs, List.foldlM_append, hg]
        cases g st.1 c with
        | error e => exact ⟨rfl, fun st h => by cases h⟩
        | ok s =>
          simp only [ok_bind]
          cases o st.2 c s with
          | error e => exact ⟨rfl, fun st h => by cases h⟩
          | ok t => exact ⟨rfl, fun st h => by cases h; rfl⟩
  by_cases h : Machine.toInt z ≤ Machine.toInt n
  · exact (main (Machine.toInt n - Machine.toInt z).toNat n (by omega) (by omega)).1
  · rw [mRange_empty (by omega)]; rfl

/--
A loop over positions against a loop over the items. `R` says how the two states are related after
the items seen so far, so it can talk about "everything before this item".
-/
theorem foldlM_positions {f : σ → α → Res σ} {g : τ → γ → τ} (R : List γ → σ → τ → Prop) (xs : List γ) (z n : α) (s : σ) (t : τ)
    (hz : Machine.toInt z = 0) (hn : Machine.toInt n = len xs) (h0 : R [] s t)
    (step : ∀ pre x post i s t, xs = pre ++ x :: post → Machine.toInt i = len pre → R pre s t →
      ∃ s', f s i = .ok s' ∧ R (pre ++ [x]) s' (g t x)) :
    ∃ s', List.foldlM (m := Res) f s (mRange z n) = .ok s' ∧ R xs s' (xs.foldl g t) := by
  have h1 := Machine.le_hi n
  have h2 := Machine.lo_le z
  have main : ∀ post pre : List γ, ∀ s t, ∀ a : α, xs = pre ++ post → Machine.toInt a = len pre → R pre s t →
      ∃ s', List.foldlM (m := Res) f s (mRange a n) = .ok s' ∧ R xs s' (post.foldl g t) := by
    intro post
    induction post with
    | nil =>
      intro pre s t a hx ha hr
      rw [List.append_nil] at hx
      subst hx
      rw [mRange_empty (by omega)]
      exact ⟨s, rfl, hr⟩
    | cons x post ih =>
      intro pre s t a hx ha hr
      obtain ⟨s', hs, hr'⟩ := step pre x post a s t hx ha hr
      have hl : len xs = len pre + 1 + len post := by rw [hx, len_append, len_cons]; omega
      have := len_nonneg post
      have := len_nonneg pre
      have hb : Machine.toInt (Machine.ofInt (Machine.toInt a + 1) : α) = Machine.toInt a + 1 := Machine.toInt_ofInt _ (by omega) (by omega)
      rw [mRange_cons (by omega) hb, foldlM_cons, hs, ok_bind]
      exact ih (pre ++ [x]) s' (g t x) _ (by simp [hx]) (by rw [hb, ha]; simp) hr'
  exact main xs [] s t z rfl (by simpa using hz) h0

/--
A value `W i` worked out from nothing in every pass, against one that is carried along: `roll` makes
`W (i + 1)` out of `W i`. `o` is what a pass does with the value. `P` lists errors of the old code
that need no care: `(· = .ub)` in C++, and none in Java.
-/
theorem foldlM_sliding (P : Err → Prop) (W : α → Res σ) (roll : σ → α → Res σ) (o : τ → σ → Res τ) (t0 : τ) (z one n : α)
    (h1 : Machine.toInt one = Machine.toInt z + 1) (hn : Machine.toInt one ≤ Machine.toInt n)
    (hroll : ∀ i j s, Machine.toInt z ≤ Machine.toInt i → Machine.toInt j = Machine.toInt i + 1 → Machine.toInt j < Machine.toInt n →
      W i = .ok s → (∃ e, P e ∧ W j = .error e) ∨ roll s j = W j) :
    (∃ e, P e ∧ List.foldlM (m := Res) (fun t i => W i >>= fun s => o t s) t0 (mRange z n) = .error e) ∨
      List.foldlM (m := Res) (fun t i => W i >>= fun s => o t s) t0 (mRange z n) =
        (W z >>= fun s => o t0 s >>= fun t =>
          List.foldlM (m := Res) (fun (st : σ × τ) j => roll st.1 j >>= fun s => o st.2 s >>= fun t => .ok (s, t)) (s, t) (mRange one n) >>=
            fun st => .ok st.2) := by
  have hz : mRange z one = [z] := by rw [mRange_snoc (b := z) (by omega) h1, mRange_empty (by omega)]; rfl
  have hsplit : ∀ b : α, Machine.toInt one ≤ Machine.toInt b → mRange z b = z :: mRange one b := fun b hb => mRange_cons (by omega) h1
  rw [hsplit n hn, foldlM_cons]
  cases hw : W z with
  | error e => exact .inr rfl
  | ok s0 =>
    simp only [ok_bind]
    cases ho : o t0 s0 with
    | error e => exact .inr rfl
    | ok t1 =>
      simp only [ok_bind]
      have main : ∀ k : Nat, ∀ a : α, Machine.toInt n = Machine.toInt a + k → Machine.toInt one ≤ Machine.toInt a → ∀ s t, ∀ c : α,
          Machine.toInt a = Machine.toInt c + 1 → W c = .ok s →
          (∃ e, P e ∧ List.foldlM (m := Res) (fun t i => W i >>= fun s => o t s) t (mRange a n) = .error e) ∨
            List.foldlM (m := Res) (fun t i => W i >>= fun s => o t s) t (mRange a n) =
              (List.foldlM (m := Res) (fun (st : σ × τ) j => roll st.1 j >>= fun s => o st.2 s >>= fun t => .ok (s, t)) (s, t) (mRange a n) >>=
                fun st => .ok st.2) := by
        intro k
        induction k with
        | zero => intro a ha _ s t c _ _; rw [mRange_empty (by omega)]; exact .inr rfl
        | succ k ih =>
          intro a ha h1a s t c hc hWc
          have h3 := Machine.le_hi n
          have h4 := Machine.lo_le a
          have hb : Machine.toInt (Machine.ofInt (Machine.toInt a + 1) : α) = Machine.toInt a + 1 := Machine.toInt_ofInt _ (by omega) (by omega)
          rw [mRange_cons (by omega) hb, foldlM_cons, foldlM_cons]
          rcases hroll c a s (by omega) hc (by omega) hWc with ⟨e, he, hW⟩ | hW
          · rw [hW]; exact .inl ⟨e, he, rfl⟩
          · rw [hW]
            cases hWa : W a with
            | error e => exact .inr rfl
            | ok s' =>
              simp only [ok_bind]
              cases o t s' with
              | error e => exact .inr rfl
              | ok t' =>
                simp only [ok_bind]
                exact ih _ (by omega) (by omega) s' t' a hb hWa
      exact main (Machine.toInt n - Machine.toInt one).toNat one (by omega) (by omega) s0 t1 z h1 hw

/-! ## Loops that look items up by position -/

/-- The items at positions `a` to `b`, as the program reads them. `p i` is how it writes the position. -/
theorem lookups (e : Err) (xs : List γ) (a b : α) (p : α → Int) (ha : 0 ≤ Machine.toInt a) (hb : Machine.toInt b ≤ len xs)
    (hp : ∀ i ∈ mRange a b, p i = Machine.toInt i) :
    (mRange a b).map (fun i => idx e xs (p i)) = ((xs.drop (Machine.toInt a).toNat).take (Machine.toInt b - Machine.toInt a).toNat).map .ok := by
  simp only [len] at hb
  apply List.ext_getElem
  · simp [length_mRange]; omega
  · intro k h1 h2
    simp only [List.length_map] at h1
    have h3 := getElem_mRange h1
    simp only [length_mRange] at h1
    rw [List.getElem_map, List.getElem_map, hp _ (List.getElem_mem _), h3, List.getElem_take, List.getElem_drop]
    have : Machine.toInt a + (k : Int) = (((Machine.toInt a).toNat + k : Nat) : Int) := by omega
    rw [this, idx_eq_ok]

/-- A loop that looks something up in every pass is a loop over the pairs of position and item. -/
theorem foldlM_lookup {get : ι → Res γ} (g : σ → ι → γ → Res σ) (is : List ι) (ys : List γ) (s : σ) (h : is.map get = ys.map .ok) :
    List.foldlM (m := Res) (fun s i => get i >>= g s i) s is = List.foldlM (m := Res) (fun s (p : ι × γ) => g s p.1 p.2) s (is.zip ys) := by
  induction is generalizing ys s with
  | nil => rfl
  | cons i is ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [List.zip_cons_cons, foldlM_cons, foldlM_cons, h.1, ok_bind]
      exact bind_congr_right fun s' _ => ih ys s' h.2

theorem loopStep_lookup {ρ : Type} {get : ι → Res γ} (g : σ → ι → γ → Res (Step σ ρ)) (is : List ι) (ys : List γ) (s : σ) (h : is.map get = ys.map .ok) :
    loopStep (fun s i => get i >>= g s i) s is = loopStep (fun s (p : ι × γ) => g s p.1 p.2) s (is.zip ys) := by
  induction is generalizing ys s with
  | nil => rfl
  | cons i is ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.zip_cons_cons, loopStep, h.1, ok_bind]
      split <;> first | rfl | exact ih ys _ h.2

theorem foldlM_zip_right (g : σ → γ → Res σ) (is : List ι) (ys : List γ) (s : σ) (h : is.length = ys.length) :
    List.foldlM (m := Res) (fun s (p : ι × γ) => g s p.2) s (is.zip ys) = List.foldlM (m := Res) g s ys := by
  induction is generalizing ys s with
  | nil => cases ys <;> simp_all
  | cons i is ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      rw [List.zip_cons_cons, foldlM_cons, foldlM_cons]
      exact bind_congr_right fun s' _ => ih ys s' (by simpa using h)

/-- `for (j = a; j < b; j++) { ... xs[j] ... }` is a loop over the items from `a` to `b`, when `j` is used for nothing else. -/
theorem foldlM_window (e : Err) (xs : List γ) (g : σ → γ → Res σ) (s : σ) (a b : α) (p : α → Int) (ha : 0 ≤ Machine.toInt a)
    (hb : Machine.toInt b ≤ len xs) (hp : ∀ i ∈ mRange a b, p i = Machine.toInt i) :
    List.foldlM (m := Res) (fun s i => idx e xs (p i) >>= g s) s (mRange a b) =
      List.foldlM (m := Res) g s ((xs.drop (Machine.toInt a).toNat).take (Machine.toInt b - Machine.toInt a).toNat) := by
  have h := lookups e xs a b p ha hb hp
  rw [foldlM_lookup (fun s _ x => g s x) _ _ s h, foldlM_zip_right]
  simpa using congrArg List.length h

/-! ## Searching a list against looking up in a map -/
section Maps
variable {κ : Type} [DecidableEq κ]

/-- A search that stops at the first hit. -/
theorem loopStep_find {ρ β : Type} (key : γ → κ) (value : γ → β) (k : κ) (xs : List γ) (s : β) :
    loopStep (ρ := ρ) (fun s x => if key x = k then .ok (.stop (value x)) else .ok (.next s)) s xs =
      .ok (.inl (((xs.find? fun x => decide (key x = k)).map value).getD s)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : key x = k <;> simp [loopStep, h, ih]

/-- A map that keeps the first value for every key gives what a search for the first hit gives. -/
theorem first_by {β : Type} (key : γ → κ) (value : γ → β) (xs : List γ) (d : Dict κ β) (k : κ) :
    dictGet? (xs.foldl (fun d x => if ¬(dictHas d (key x) = true) then dictSet d (key x) (value x) else d) d) k =
      (dictGet? d k).or ((xs.find? fun x => decide (key x = k)).map value) := by
  induction xs generalizing d with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    by_cases h : key x = k
    · subst h
      cases hd : dictGet? d (key x) <;> simp [dictHas, hd]
    · cases hd : dictGet? d (key x) <;> simp [dictHas, hd, h]

/-- Totals per key in one pass, against one pass for each key. `z` is the empty total. -/
theorem total_by {β : Type} (key : γ → κ) (value : γ → β) (f : β → β → β) (z : β) (hz : ∀ v, f z v = v) (xs : List γ) (d : Dict κ β) (k : κ) :
    (dictGet? (xs.foldl (fun d x => dictSet d (key x) (match dictGet? d (key x) with | some old => f old (value x) | none => value x)) d) k).getD z =
      xs.foldl (fun s x => if key x = k then f s (value x) else s) ((dictGet? d k).getD z) := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    congr 1
    by_cases h : key x = k
    · subst h
      cases dictGet? d (key x) <;> simp [hz]
    · simp [h]

end Maps

/-! ## Casts and sums in C++ -/

theorem toInt_conv_i32_u64 {a : Int32} (h : 0 ≤ Machine.toInt a) : Machine.toInt (conv a : UInt64) = Machine.toInt a := by
  have := i32_bounds a
  exact Machine.toInt_ofInt (α := UInt64) _ (by simp only [Machine.lo]; omega) (by simp only [Machine.hi]; omega)

/-- `static_cast<int>(xs.size())` is never more than the real length. -/
theorem size_as_int_le (xs : List γ) (h : len xs ≤ 9223372036854775807) :
    Machine.toInt (conv (Machine.ofInt (len xs) : UInt64) : Int32) ≤ len xs := by
  have h0 := len_nonneg xs
  rw [conv, Machine.toInt_ofInt (α := UInt64) _ (by simp only [Machine.lo]; omega) (by simp only [Machine.hi]; omega)]
  show (Int32.ofInt (len xs)).toInt ≤ len xs
  rw [Int32.toInt_ofInt]
  have hs : (Int32.size : Int) = 4294967296 := rfl
  rw [Int.bmod_def, hs]
  split <;> omega

/-- What the exact sum is when no step of it overflowed. -/
theorem foldlM_cAdd_ok {xs : List α} {s r : α} (h : List.foldlM (m := Res) cAdd s xs = .ok r) :
    Machine.toInt r = Machine.toInt s + (xs.map Machine.toInt).sum := by
  induction xs generalizing s with
  | nil => cases h; simp
  | cons x xs ih =>
    rw [foldlM_cons] at h
    cases hx : cAdd s x with
    | error e => rw [hx] at h; cases h
    | ok t =>
      rw [hx] at h
      have := (cAdd_ok_iff.mp hx).2.2
      rw [ih h, this, List.map_cons, List.sum_cons]; omega

/-- A window moves by one: taking the old item off first and then adding the new one never overflows,
because what is left in between was itself a sum on the way to the next window. -/
theorem cAdd_slide {z x y s s' : α} {xs : List α} (hz : Machine.toInt z = 0) (h1 : List.foldlM (m := Res) cAdd z (x :: xs) = .ok s)
    (h2 : List.foldlM (m := Res) cAdd z (xs ++ [y]) = .ok s') : ∃ t, cSub s x = .ok t ∧ cAdd t y = .ok s' := by
  rw [List.foldlM_append] at h2
  cases ht : List.foldlM (m := Res) cAdd z xs with
  | error e => rw [ht] at h2; cases h2
  | ok t =>
    rw [ht, ok_bind, foldlM_cons] at h2
    refine ⟨t, cSub_ok_iff.mpr ?_, by simpa using h2⟩
    have e1 := foldlM_cAdd_ok h1
    have e2 := foldlM_cAdd_ok ht
    have := Machine.lo_le t
    have := Machine.le_hi t
    rw [List.map_cons, List.sum_cons] at e1
    omega

/-- Moving the start out of a wrapping sum, for Java and unsigned C++. -/
theorem foldl_add_start {R : Type} [Lean.Grind.Ring R] (xs : List R) (s : R) : xs.foldl (· + ·) s = s + xs.foldl (· + ·) 0 := by
  induction xs generalizing s with
  | nil => simp only [List.foldl_nil]; grind
  | cons x xs ih => rw [List.foldl_cons, List.foldl_cons, ih, ih (0 + x)]; grind

end NL
