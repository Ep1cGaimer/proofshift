/-! Small facts -/

def chk (r : Res UInt8) (y : UInt8) : Bool := match r with | .ok x => x == y | .error _ => false

theorem of_chk {r : Res UInt8} {y : UInt8} (h : chk r y = true) : r = .ok y := by
  cases r with
  | error e => simp [chk] at h
  | ok x => simp [chk] at h; rw [h]

/-- The admissible bit widths `w`, samples per byte `k` and factors `f`. -/
def Good (w k f : Nat) : Prop :=
  (w = 1 ∧ k = 8 ∧ f = 1) ∨ (w = 1 ∧ k = 8 ∧ f = 255) ∨ (w = 2 ∧ k = 4 ∧ f = 1) ∨ (w = 2 ∧ k = 4 ∧ f = 85) ∨
  (w = 4 ∧ k = 2 ∧ f = 1) ∨ (w = 4 ∧ k = 2 ∧ f = 17) ∨ (w = 8 ∧ k = 1 ∧ f = 1)

/-- Sample `j` of the byte `v`. -/
def G (w f : Nat) (v : UInt8) (j : Nat) : UInt8 := UInt8.ofNat (((v.toNat / 2 ^ (8 - w * (j + 1))) % 2 ^ w) * f)

theorem byte_all {p : UInt8 → Prop} (h : ∀ n, n < 256 → p (UInt8.ofNat n)) (v : UInt8) : p v := by
  have := h v.toNat (by have := v.toNat_lt; omega)
  rwa [UInt8.ofNat_toNat] at this

theorem sample_ok {w k f : Nat} (h : Good w k f) (v : UInt8) (j : Nat) (hj : j < k) :
    ∃ u, pyShr (byteInt v) (8 - (w : Int) - (w : Int) * (j : Int)) = .ok u ∧
      toByte (pyAnd u (((2 ^ w : Nat) : Int) - 1) * (f : Int)) = .ok (G w f v j) := by
  have key : ∀ v : UInt8, ∀ j, j < k → chk (pyShr (byteInt v) (8 - (w : Int) - (w : Int) * (j : Int)) >>= fun u =>
      toByte (pyAnd u (((2 ^ w : Nat) : Int) - 1) * (f : Int))) (G w f v j) = true := by
    apply byte_all
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      decide +kernel
  have h1 := of_chk (key v j hj)
  cases hs : pyShr (byteInt v) (8 - (w : Int) - (w : Int) * (j : Int)) with
  | error e => rw [hs] at h1; simp at h1
  | ok u => rw [hs] at h1; exact ⟨u, rfl, h1⟩

theorem flat_get (g : UInt8 → Nat → UInt8) (k : Nat) (hk : 0 < k) : ∀ (d : List UInt8) (i : Nat), i < d.length * k →
    (d.flatMap fun v => (List.range k).map (g v))[i]? = some (g (d.getD (i / k) 0) (i % k)) := by
  intro d
  induction d with
  | nil => intro i h; simp at h
  | cons v d ih =>
    intro i h
    rw [List.flatMap_cons]
    by_cases hi : i < k
    · rw [List.getElem?_append_left (by simpa using hi)]
      simp [hi, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
    · have hle : k ≤ i := by omega
      rw [List.getElem?_append_right (by simpa using hle)]
      have h2 : i - k < d.length * k := by
        rw [List.length_cons, Nat.add_mul] at h; omega
      have h3 := ih (i - k) h2
      simp only [List.length_map, List.length_range]
      rw [h3, Nat.div_eq_sub_div hk hle, Nat.mod_eq_sub_mod hle]
      simp

theorem flat_length (g : UInt8 → Nat → UInt8) (k : Nat) (d : List UInt8) :
    (d.flatMap fun v => (List.range k).map (g v)).length = d.length * k := by
  induction d with
  | nil => simp
  | cons v d ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.add_mul]; simp; omega

/-! Tables -/

theorem mapM_ok {α β : Type} (f : α → Res β) (h : α → β) (xs : List α) (H : ∀ x ∈ xs, f x = .ok (h x)) :
    List.mapM (m := Res) f xs = .ok (xs.map h) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [mapM_cons', H x (by simp), ih fun y hy => H y (by simp [hy])]; rfl

theorem pyRange_nat (n : Nat) : pyRange 0 (n : Int) = (List.range n).map (fun k : Nat => (k : Int)) := by
  simp [pyRange]

theorem table_ok (f : Int → Res UInt8) (h : Nat → UInt8) (H : ∀ n : Nat, n < 256 → f (n : Int) = .ok (h n)) :
    List.mapM (m := Res) f (pyRange 0 256) = .ok ((List.range 256).map h) := by
  have e : pyRange 0 256 = (List.range 256).map (fun k : Nat => (k : Int)) := pyRange_nat 256
  rw [e, mapM_ok f (fun x => h x.toNat)]
  · rw [List.map_map]; rfl
  · intro x hx
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hx
    rw [H n (List.mem_range.1 hn)]; simp

theorem translate_ok (d : List UInt8) (h : Nat → UInt8) :
    pyTranslate d ((List.range 256).map h) = .ok (d.map fun b => h b.toNat) := by
  have : ∀ b : UInt8, b.toNat < 256 := fun b => by have := b.toNat_lt; omega
  simp [pyTranslate, this]

/-! Splitting every byte into two -/

theorem set_evens (n : Nat) (hn : 0 < n) (ys : List UInt8) (hy : ys.length = n) :
    pySetStepBytes (List.replicate (2 * n) 0) none none 2 ys =
      .ok ((List.range (2 * n)).map fun i => if i % 2 = 0 then ys.getD (i / 2) 0 else 0) := by
  have hne : ys ≠ [] := by intro h; subst h; simp at hy; omega
  have hl : ys.length = (2 * n - 0 + (2 : Int).toNat - 1) / (2 : Int).toNat := by
    rw [hy]; show n = (2 * n - 0 + 2 - 1) / 2; omega
  simp only [pySetStepBytes, hne, if_false, pySetStep, pyStart, pyStop, List.length_replicate]
  rw [if_pos hl]
  congr 1
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 2 * n
  · by_cases h2 : i % 2 = 0 <;> simp [hi, h2, onStep, List.getElem?_zipIdx, List.getElem?_replicate, List.getElem?_map]
  · simp [hi, List.getElem?_zipIdx, List.getElem?_replicate, List.getElem?_map]

theorem set_odds (n : Nat) (hn : 0 < n) (xs ys : List UInt8) (hx : xs.length = 2 * n) (hy : ys.length = n) :
    pySetStepBytes xs (some 1) none 2 ys =
      .ok ((List.range (2 * n)).map fun i => if i % 2 = 0 then xs.getD i 0 else ys.getD (i / 2) 0) := by
  have hne : ys ≠ [] := by intro h; subst h; simp at hy; omega
  have hb : pyBound (2 * n) 1 = 1 := by simp [pyBound]; omega
  have hl : ys.length = (2 * n - 1 + (2 : Int).toNat - 1) / (2 : Int).toNat := by
    rw [hy]; show n = (2 * n - 1 + 2 - 1) / 2; omega
  simp only [pySetStepBytes, hne, if_false, pySetStep, pyStart, pyStop, hx, hb]
  rw [if_pos hl]
  congr 1
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 2 * n
  · have hi' : i < xs.length := by omega
    by_cases h2 : i % 2 = 0
    · have h3 : onStep 1 (2 * n) (2 : Int).toNat i = false := by
        simp only [onStep, decide_eq_false_iff_not]; show ¬(1 ≤ i ∧ i < 2 * n ∧ (i - 1) % 2 = 0); omega
      simp [hi, hi', h2, h3, List.getElem?_zipIdx, List.getElem?_map]
    · have h3 : onStep 1 (2 * n) (2 : Int).toNat i = true := by
        simp only [onStep, decide_eq_true_eq]; show (1 ≤ i ∧ i < 2 * n ∧ (i - 1) % 2 = 0); omega
      have h4 : (i - 1) / (2 : Int).toNat = i / 2 := by show (i - 1) / 2 = i / 2; omega
      have h5 : i / 2 < ys.length := by omega
      simp [hi, hi', h2, h3, h4, h5, List.getElem?_zipIdx, List.getElem?_map]
  · have hi' : ¬ i < xs.length := by omega
    simp [hi, hi', List.getElem?_zipIdx, List.getElem?_map]; omega

def pairG (a c : UInt8 → UInt8) (v : UInt8) (j : Nat) : UInt8 := if j = 0 then a v else c v

theorem set_both (d : List UInt8) (a c : UInt8 → UInt8) :
    (pySetStepBytes (List.replicate (2 * d.length) 0) none none 2 (d.map a) >>= fun r =>
      pySetStepBytes r (some 1) none 2 (d.map c)) = .ok (d.flatMap fun v => [a v, c v]) := by
  by_cases h0 : d = []
  · subst h0; rfl
  have hn : 0 < d.length := List.length_pos_iff.2 h0
  rw [set_evens d.length hn _ (by simp), ok_bind, set_odds d.length hn _ _ (by simp) (by simp)]
  congr 1
  have e : (d.flatMap fun v => [a v, c v]) = d.flatMap fun v => (List.range 2).map (pairG a c v) := rfl
  rw [e]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 2 * d.length
  · rw [flat_get _ 2 (by omega) d i (by omega)]
    have h5 : i / 2 < d.length := by omega
    by_cases h2 : i % 2 = 0
    · simp [hi, h2, h5, pairG]
    · simp [hi, h2, h5, pairG]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by rw [flat_length]; omega)]

def hi (w : Nat) (v : UInt8) : UInt8 := UInt8.ofNat (v.toNat / 2 ^ w)
def lo (w : Nat) (v : UInt8) : UInt8 := UInt8.ofNat (v.toNat % 2 ^ w)

theorem split_ok {F : Type} [Flt F] (E : Ext F) (d : List UInt8) (w : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4) :
    New._split_bytes E d (w : Int) = .ok (d.flatMap fun v => [hi w v, lo w v]) := by
  have h1 : ∀ n : Nat, n < 256 → (pyShr (n : Int) (w : Int) >>= fun u => toByte u >>= fun u => .ok u) = .ok (UInt8.ofNat (n / 2 ^ w)) := by
    intro n hn
    apply of_chk
    revert n
    rcases hw with rfl | rfl | rfl <;> decide +kernel
  have h2 : ∀ n : Nat, n < 256 → (pyShl 1 (w : Int) >>= fun u => toByte (pyAnd (n : Int) (u - 1)) >>= fun u => .ok u) = .ok (UInt8.ofNat (n % 2 ^ w)) := by
    intro n hn
    apply of_chk
    revert n
    rcases hw with rfl | rfl | rfl <;> decide +kernel
  have h0 : filled ((2 : Int) * len d) (0 : UInt8) = .ok (List.replicate (2 * d.length) 0) := by
    have e : (2 : Int) * len d = ((2 * d.length : Nat) : Int) := by simp [len]
    rw [e]; simp [filled]; omega
  unfold New._split_bytes
  simp only [pure_eq_ok]
  rw [h0, ok_bind, table_ok _ _ h1, ok_bind, translate_ok, ok_bind]
  have h3 := table_ok _ _ h2
  simp only [h3, ok_bind, translate_ok, bind_ok_right]
  exact set_both d (hi w) (lo w)

theorem main : Prog.Statement := by
  trace_state
  sorry
