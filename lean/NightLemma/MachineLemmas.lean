import NightLemma.Machine
import NightLemma.Lemmas
/-!
# Reusable lemmas for C++ and Java

For Java and unsigned C++, `grind` proves equations between sums and products by itself, because
wrapping integers are a ring. For signed C++, turn `cAdd` and the others into whole numbers with
`cAdd_ok_iff` and use `omega`.
-/
namespace NL

variable {α β γ σ : Type} [Machine α] [Machine β]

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

/-! ## Counted loops -/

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

end NL
