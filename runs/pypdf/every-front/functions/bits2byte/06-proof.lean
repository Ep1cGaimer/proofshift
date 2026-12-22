/-! ## Loops over a range, and a buffer that fills up from the left -/

theorem fold_range {σ : Type} (f : σ → Int → Res σ) (s : σ) (I : Nat → σ) (n : Nat) (h0 : I 0 = s)
    (h : ∀ k, k < n → f (I k) (k : Int) = .ok (I (k + 1))) :
    List.foldlM (m := Res) f s (pyRange 0 (n : Int)) = .ok (I n) := by
  subst h0
  have hr : pyRange 0 (n : Int) = (List.range n).map (fun k : Nat => (k : Int)) := by
    simp [pyRange]
  rw [hr]
  clear hr
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.foldlM_append, ih (fun k hk => h k (by omega))]
    simp only [ok_bind, List.map_cons, List.map_nil]
    rw [foldlM_cons, h n (by omega)]
    rfl

/-- The first `k` of `n` bytes are done, the others are still 0. -/
def done (q : Nat → UInt8) (n k : Nat) : List UInt8 := (List.range k).map q ++ List.replicate (n - k) 0

theorem done_zero (q : Nat → UInt8) (n : Nat) : done q n 0 = List.replicate n 0 := by simp [done]

theorem done_length (q : Nat → UInt8) (n k : Nat) (h : k ≤ n) : (done q n k).length = n := by
  simp [done]; omega

theorem done_set (q : Nat → UInt8) (n k : Nat) (h : k < n) (i : Int) (hi : i = (k : Int)) :
    pyModify (done q n k) i (fun _ => .ok (q k)) = .ok (done q n (k + 1)) := by
  subst hi
  have hl := done_length q n k (by omega)
  have hp : pyPos (done q n k).length (k : Int) = some k := by simp [pyPos, hl, h]
  have hg : (done q n k)[k]? = some ((done q n k)[k]'(by omega)) := List.getElem?_eq_getElem _
  simp only [pyModify, hp, hg, ok_bind, pure_eq_ok]
  congr 1
  unfold done
  obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
  rw [hm, show n - (k + 1) = m by omega, List.range_succ, List.replicate_succ,
    List.set_append_right _ _ (by simp)]
  simp

theorem done_slice (q : Nat → UInt8) (n a w : Nat) (h : a + w ≤ n) (i j : Int) (hi : i = (a : Int)) (hj : j = ((a + w : Nat) : Int)) :
    pySliceSet (done q n a) (some i) (some j) ((List.range w).map fun x => q (a + x)) = done q n (a + w) := by
  subst hi hj
  have hl := done_length q n a (by omega)
  have h1 : pyStart (done q n a).length (some (a : Int)) = a := by simp [pyStart, pyBound, hl]; omega
  have h2 : pyStop (done q n a).length (some ((a + w : Nat) : Int)) = a + w := by
    simp only [pyStop, pyBound, hl]; rw [ite_eq_left (by omega)]; omega
  unfold pySliceSet
  rw [h1, h2, Nat.max_eq_right (Nat.le_add_right a w)]
  unfold done
  rw [List.take_left' (by simp), List.drop_append, List.drop_eq_nil_of_le (by simp)]
  simp only [List.length_map, List.length_range, List.nil_append, List.drop_replicate, List.range_add, List.map_append, List.map_map]
  rw [show n - a - (a + w - a) = n - (a + w) by omega]
  rfl

/-! ## One sample -/

/-- The sample that starts `s` bits above the lowest bit of the byte `u`. -/
def smp (m f : Nat) (u : UInt8) (s : Nat) : UInt8 := UInt8.ofNat (((u.toNat / 2 ^ s) &&& m) * f)

theorem fdiv_nat (a b : Nat) : Int.fdiv (a : Int) (b : Int) = ((a / b : Nat) : Int) := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]; rfl

theorem pyAnd_nat (a b : Nat) : pyAnd (a : Int) (b : Int) = ((a &&& b : Nat) : Int) := rfl

theorem toByte_nat (a : Nat) (h : a ≤ 255) : toByte (a : Int) = .ok (UInt8.ofNat a) := by
  simp only [toByte]; rw [ite_eq_left (by omega)]; rfl

theorem toByte_smp (m f : Nat) (hm : m * f ≤ 255) (a : Nat) :
    toByte (pyAnd (a : Int) (m : Int) * (f : Int)) = .ok (UInt8.ofNat ((a &&& m) * f)) := by
  rw [pyAnd_nat]
  have h : (a &&& m) * f ≤ m * f := Nat.mul_le_mul_right f Nat.and_le_right
  rw [show (((a &&& m : Nat) : Int) * (f : Int)) = (((a &&& m) * f : Nat) : Int) by simp]
  exact toByte_nat _ (by omega)

theorem read_smp (m f : Nat) (hm : m * f ≤ 255) (u : UInt8) (s : Nat) (z : Int) (hz : z = (s : Int)) :
    (pyShr (byteInt u) z >>= fun v => toByte (pyAnd v (m : Int) * (f : Int))) = .ok (smp m f u s) := by
  subst hz
  have h : pyShr (byteInt u) (s : Int) = .ok ((u.toNat / 2 ^ s : Nat) : Int) := by
    simp only [pyShr, byteInt]
    rw [ite_eq_right (by omega), Int.toNat_natCast, show ((2 : Int) ^ s) = ((2 ^ s : Nat) : Int) by simp, fdiv_nat]
  rw [h, ok_bind, toByte_smp m f hm]
  rfl

theorem pyGet_nat (d : List UInt8) (k : Nat) (h : k < d.length) (i : Int) (hi : i = (k : Int)) :
    pyGet d i = .ok (d[k]?.getD 0) := by
  subst hi
  simp [pyGet, pyPos, h]

/-- What belongs at position `i` of the result: sample `i % w` of row `i / w`. -/
def px (d : List UInt8) (w r b m f i : Nat) : UInt8 :=
  smp m f (d[i / w * r + i % w * b / 8]?.getD 0) (8 - b - i % w * b % 8)

theorem px_at (d : List UInt8) (w r b m f y x : Nat) (h : x < w) :
    px d w r b m f (y * w + x) = smp m f (d[y * r + x * b / 8]?.getD 0) (8 - b - x * b % 8) := by
  have h1 : (y * w + x) / w = y := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h]; rfl
  have h2 : (y * w + x) % w = x := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  simp only [px, h1, h2]

/-! ## The counters of the two loops, for each of the four sizes -/

theorem old_start (b W y r : Nat) (hb : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8) :
    (if ¬(if y = 0 then 8 - (b : Int) else 8 - (b : Int) - ((W * b % 8 : Nat) : Int)) = 8 - (b : Int) then
        ((if y = 0 then 0 else ((y * r : Nat) : Int) - if W * b % 8 = 0 then 0 else 1) + 1, 8 - (b : Int))
      else
        (if y = 0 then 0 else ((y * r : Nat) : Int) - if W * b % 8 = 0 then 0 else 1,
          if y = 0 then 8 - (b : Int) else 8 - (b : Int) - ((W * b % 8 : Nat) : Int)))
      = (((y * r : Nat) : Int), 8 - (b : Int)) := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  · have h : ¬ y = 0 := by omega
    simp only [h, ite_false]
    by_cases hW : W * b % 8 = 0
    · simp [hW]
    · have h' : ¬ (8 - (b : Int) - ((W * b % 8 : Nat) : Int) = 8 - (b : Int)) := by omega
      rw [ite_eq_left h', ite_eq_right hW]
      congr 1; omega

theorem old_next (b x a : Nat) (hb : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8) :
    (if 8 - (b : Int) - ((x * b % 8 : Nat) : Int) - (b : Int) < 0 then (((a + x * b / 8 : Nat) : Int) + 1, 8 - (b : Int))
      else (((a + x * b / 8 : Nat) : Int), 8 - (b : Int) - ((x * b % 8 : Nat) : Int) - (b : Int)))
      = (((a + (x + 1) * b / 8 : Nat) : Int), 8 - (b : Int) - (((x + 1) * b % 8 : Nat) : Int)) := by
  split <;> rename_i h <;> rcases hb with rfl | rfl | rfl | rfl <;> refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

theorem bit_nat (b x : Nat) (hb : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8) :
    8 - (b : Int) - ((x * b % 8 : Nat) : Int) = ((8 - b - x * b % 8 : Nat) : Int) := by
  rcases hb with rfl | rfl | rfl | rfl <;> omega

theorem old_end (b W y r : Nat) (hb : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8) (hr : r = (W * b + 7) / 8) :
    ((y * r + W * b / 8 : Nat) : Int) = (((y + 1) * r : Nat) : Int) - if W * b % 8 = 0 then 0 else 1 := by
  rw [Nat.succ_mul]
  split <;> rcases hb with rfl | rfl | rfl | rfl <;> omega

theorem new_next (b x a : Nat) (hb : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8) :
    (if ¬(if x = 0 then 0 else 8 - (b : Int) - (((x - 1) * b % 8 : Nat) : Int)) = 0 then
        ((if x = 0 then 0 else 8 - (b : Int) - (((x - 1) * b % 8 : Nat) : Int)) - (b : Int),
          if x = 0 then (a : Int) - 1 else ((a + (x - 1) * b / 8 : Nat) : Int))
      else (8 - (b : Int), (if x = 0 then (a : Int) - 1 else ((a + (x - 1) * b / 8 : Nat) : Int)) + 1))
      = (((8 - b - x * b % 8 : Nat) : Int), ((a + x * b / 8 : Nat) : Int)) := by
  cases x with
  | zero => rcases hb with rfl | rfl | rfl | rfl <;> simp
  | succ x =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    split <;> rename_i h <;> rcases hb with rfl | rfl | rfl | rfl <;> refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

theorem new_end (b W y r : Nat) (hb : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8) (hr : r = (W * b + 7) / 8) :
    (if W = 0 then ((y * r : Nat) : Int) - 1 else ((y * r + (W - 1) * b / 8 : Nat) : Int)) = (((y + 1) * r : Nat) : Int) - 1 := by
  rw [Nat.succ_mul]
  split <;> rcases hb with rfl | rfl | rfl | rfl <;> omega

/-! ## Tables, and splitting the bytes of a row -/

/-- A table with one entry for each byte. -/
def table (t : Nat → UInt8) : List UInt8 := (List.range 256).map t

theorem mapM_table (g : Int → Res UInt8) (t : Nat → UInt8) (h : ∀ v : Nat, v < 256 → g (v : Int) = .ok (t v)) :
    List.mapM (m := Res) g (pyRange 0 256) = .ok (table t) := by
  have hr : pyRange 0 256 = (List.range 256).map (fun k : Nat => (k : Int)) := by simp [pyRange]
  rw [hr]
  clear hr
  unfold table
  have h' : ∀ v ∈ List.range 256, g ((v : Nat) : Int) = .ok (t v) := fun v hv => h v (List.mem_range.1 hv)
  revert h'
  generalize List.range 256 = l
  intro h'
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, mapM_cons', h' x (by simp), ok_bind, ih (fun v hv => h' v (by simp [hv]))]
    rfl

theorem translate_table (xs : List UInt8) (t : Nat → UInt8) :
    pyTranslate xs (table t) = .ok (xs.map fun u => t u.toNat) := by
  have hl : (table t).length = 256 := by simp [table]
  rw [pyTranslate, ite_eq_left hl]
  congr 1
  apply List.map_congr_left
  intro u _
  have : u.toNat < 256 := u.toNat_lt
  simp [table, this]

/-- Item `i`, or 0 past the end. -/
def at0 (xs : List UInt8) (i : Nat) : UInt8 := xs[i]?.getD 0

/-- What one split leaves: every byte becomes two. -/
def halves (t : Nat → UInt8) (xs : List UInt8) : List UInt8 :=
  (List.range (2 * xs.length)).map fun i => if i % 2 = 0 then t (at0 xs (i / 2)).toNat else at0 xs (i / 2)

theorem halves_length (t : Nat → UInt8) (xs : List UInt8) : (halves t xs).length = 2 * xs.length := by simp [halves]

theorem halves_at (t : Nat → UInt8) (xs : List UInt8) (i : Nat) (h : i < 2 * xs.length) :
    at0 (halves t xs) i = if i % 2 = 0 then t (at0 xs (i / 2)).toNat else at0 xs (i / 2) := by
  rw [at0, halves, List.getElem?_map, List.getElem?_range h]
  rfl

theorem split_bytes {F : Type} [Flt F] (E : Ext F) (xs : List UInt8) (t : Nat → UInt8) (hx : 0 < xs.length) :
    New._split_bytes E xs (table t) = .ok (halves t xs) := by
  have hne : xs ≠ [] := List.length_pos_iff.1 hx
  have hne' : (xs.map fun u => t u.toNat) ≠ [] := by simpa using hne
  have hf : filled (2 * len xs) (0 : UInt8) = .ok (List.replicate (2 * xs.length) 0) := by
    rw [filled, ite_eq_left (by simp [len]; omega)]
    simp only [len]
    rw [show (2 * (xs.length : Int)).toNat = 2 * xs.length by omega]
  unfold New._split_bytes
  simp only [hf, ok_bind, translate_table, pySetStepBytes, hne, hne', ite_false, pySetStep, pyStart, pyStop, pyBound,
    List.length_replicate, List.length_map]
  rw [ite_eq_left (by simp; omega), ok_bind]
  simp only [List.length_map, List.length_zipIdx, List.length_replicate]
  rw [ite_eq_left (by simp; omega)]
  simp only [ok_bind, pure_eq_ok]
  congr 1
  apply List.ext_getElem
  · simp [halves]
  intro i h1 h2
  have hi : i < 2 * xs.length := by simpa [halves] using h2
  have h3 : i / 2 < xs.length := by omega
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_replicate, halves, List.getElem_range, onStep, at0]
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · simp [h, h3, hi]
    omega
  · have h4 : (i - 1) / 2 = i / 2 := by omega
    have h5 : (i - 1) % 2 = 0 := by omega
    have h6 : 1 ≤ i := by omega
    have h7 : 1 ≤ 2 * xs.length := by omega
    simp [h, h3, h4, h5, h6, hi, h7]

/-! ## A whole row -/

/-- The byte `v` moved down by `k` bits. -/
def down (k v : Nat) : UInt8 := UInt8.ofNat (v / 2 ^ k)

theorem down_table (k : Nat) :
    List.mapM (m := Res) (fun value => (do
      let u ← toByte (Int.fdiv value (2 ^ (Int.toNat (k : Int))))
      pure u)) (pyRange 0 256) = .ok (table (down k)) := by
  apply mapM_table
  intro v hv
  rw [Int.toNat_natCast, show ((2 : Int) ^ k) = ((2 ^ k : Nat) : Int) by simp, fdiv_nat,
    toByte_nat _ (by have := Nat.div_le_self v (2 ^ k); omega)]
  rfl

/-- A split moves the first of the two bytes down by `k` more bits. -/
theorem down_halves (k s : Nat) (xs : List UInt8) (u : UInt8) (i : Nat) (h : i < 2 * xs.length)
    (hu : (at0 xs (i / 2)).toNat = u.toNat / 2 ^ s) :
    (at0 (halves (down k) xs) i).toNat = u.toNat / 2 ^ (s + if i % 2 = 0 then k else 0) := by
  rw [halves_at _ _ _ h]
  split
  · have h1 : u.toNat / 2 ^ s / 2 ^ k ≤ u.toNat := Nat.le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)
    have h2 : u.toNat < 256 := u.toNat_lt
    rw [down, hu, Nat.pow_add, ← Nat.div_div_eq_div_mul, UInt8.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt h1 h2)]
  · rw [hu]; rfl

/-- The row after the splits that `b` asks for. -/
def splits (b : Nat) (xs : List UInt8) : List UInt8 :=
  let xs := if b ≤ 4 then halves (down 4) xs else xs
  let xs := if b ≤ 2 then halves (down 2) xs else xs
  if b = 1 then halves (down 1) xs else xs

theorem splits_length (b : Nat) (xs : List UInt8) (hb : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8) :
    (splits b xs).length * b = 8 * xs.length := by
  rcases hb with rfl | rfl | rfl | rfl <;> simp [splits, halves_length] <;> omega

/-- After the splits, the lowest bits of byte `x` are sample `x`. -/
theorem splits_at (b : Nat) (xs : List UInt8) (x : Nat) (hb : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8) (h : x * b < 8 * xs.length) :
    (at0 (splits b xs) x).toNat = (at0 xs (x * b / 8)).toNat / 2 ^ (8 - b - x * b % 8) := by
  rcases hb with rfl | rfl | rfl | rfl
  · simp only [splits, show 1 ≤ 4 by omega, show 1 ≤ 2 by omega, ite_true]
    have e1 := down_halves 4 0 xs (at0 xs (x / 2 / 2 / 2)) (x / 2 / 2) (by omega) (by simp)
    have e2 := down_halves 2 _ (halves (down 4) xs) _ (x / 2) (by rw [halves_length]; omega) e1
    have e3 := down_halves 1 _ (halves (down 2) (halves (down 4) xs)) _ x (by rw [halves_length, halves_length]; omega) e2
    rw [e3, show x / 2 / 2 / 2 = x * 1 / 8 by omega]
    congr 2
    split <;> split <;> split <;> omega
  · simp only [splits, show 2 ≤ 4 by omega, show 2 ≤ 2 by omega, show ¬ 2 = 1 by omega, ite_true, ite_false]
    have e1 := down_halves 4 0 xs (at0 xs (x / 2 / 2)) (x / 2) (by omega) (by simp)
    have e2 := down_halves 2 _ (halves (down 4) xs) _ x (by rw [halves_length]; omega) e1
    rw [e2, show x / 2 / 2 = x * 2 / 8 by omega]
    congr 2
    split <;> split <;> omega
  · simp only [splits, show 4 ≤ 4 by omega, show ¬ 4 ≤ 2 by omega, show ¬ 4 = 1 by omega, ite_true, ite_false]
    have e1 := down_halves 4 0 xs (at0 xs (x / 2)) x (by omega) (by simp)
    rw [e1, show x / 2 = x * 4 / 8 by omega]
    congr 2
    split <;> omega
  · simp only [splits, show ¬ 8 ≤ 4 by omega, show ¬ 8 ≤ 2 by omega, show ¬ 8 = 1 by omega, ite_false]
    rw [show x * 8 / 8 = x by omega, show 8 - 8 - x * 8 % 8 = 0 by omega]
    simp

theorem slice_nat (xs : List UInt8) (a n : Nat) (h : a + n ≤ xs.length) (i j : Int) (hi : i = (a : Int)) (hj : j = ((a + n : Nat) : Int)) :
    pySlice xs (some i) (some j) = (xs.take (a + n)).drop a := by
  subst hi hj
  have h1 : pyBound xs.length (a : Int) = a := by rw [pyBound, ite_eq_left (by omega)]; omega
  have h2 : pyBound xs.length ((a + n : Nat) : Int) = a + n := by rw [pyBound, ite_eq_left (by omega)]; omega
  simp only [pySlice, h1, h2]

theorem maybe_split {F : Type} [Flt F] (E : Ext F) (xs : List UInt8) (t : Nat → UInt8) (hx : 0 < xs.length)
    (P Q : Prop) [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (New._split_bytes E xs (table t) >>= fun u => pure u) else pure xs : Res (List UInt8)) = .ok (if Q then halves t xs else xs) := by
  by_cases hQ : Q
  · rw [ite_eq_left (h.2 hQ), ite_eq_left hQ, split_bytes E xs t hx]; rfl
  · rw [ite_eq_right (fun hP => hQ (h.1 hP)), ite_eq_right hQ]; rfl

theorem unpack_rows {F : Type} [Flt F] (E : Ext F) (d : List UInt8) (w h r b m f : Nat) (hb : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8)
    (hm : m * f ≤ 255) (hr : r = (w * b + 7) / 8) (hd : h * r ≤ d.length) (hw : 0 < w)
    (hshl : pyShl 1 (b : Int) = .ok ((2 ^ b : Nat) : Int)) (hmask : ((2 ^ b : Nat) : Int) - 1 = (m : Int)) :
    New._unpack_rows E d (w : Int) (h : Int) (b : Int) (f : Int) = .ok (done (px d w r b m f) (h * w) (h * w)) := by
  have ht4 := down_table 4
  have ht2 := down_table 2
  have ht1 := down_table 1
  have hts : List.mapM (m := Res) (fun value => (do
      let u ← toByte ((pyAnd value (m : Int)) * (f : Int))
      pure u)) (pyRange 0 256) = .ok (table fun v => UInt8.ofNat ((v &&& m) * f)) := by
    apply mapM_table
    intro v _
    rw [toByte_smp m f hm]
  have hfill : filled ((w : Int) * (h : Int)) (0 : UInt8) = .ok (done (px d w r b m f) (h * w) 0) := by
    rw [done_zero, show ((w : Int) * (h : Int)) = ((h * w : Nat) : Int) by simp [Int.mul_comm], filled, ite_eq_left (by omega)]
    rfl
  have hdiv : pyFloorDiv ((w : Int) * (b : Int) + 7) 8 = .ok (r : Int) := by
    rw [show ((w : Int) * (b : Int) + 7) = ((w * b + 7 : Nat) : Int) by simp, hr]
    exact congrArg _ (fdiv_nat _ 8)
  unfold New._unpack_rows
  simp only [Int.cast_ofNat_Int] at ht4 ht2 ht1
  simp only [ht4, ht2, ht1, hshl, ok_bind, hmask, hts, hfill, hdiv]
  rw [fold_range _ _ (fun y => done (px d w r b m f) (h * w) (y * w)) h (by simp)]
  · rfl
  intro y hy
  have h1 : (y + 1) * w ≤ h * w := Nat.mul_le_mul_right w hy
  have h2 : (y + 1) * r ≤ h * r := Nat.mul_le_mul_right r hy
  rw [Nat.succ_mul] at h1 h2
  have hr0 : 0 < r := by rcases hb with rfl | rfl | rfl | rfl <;> omega
  rw [slice_nat d (y * r) r (by omega) _ _ (by simp) (by simp [Int.add_mul])]
  have hrow : ((d.take (y * r + r)).drop (y * r)).length = r := by simp; omega
  have hat : ∀ j, j < r → at0 ((d.take (y * r + r)).drop (y * r)) j = d[y * r + j]?.getD 0 := by
    intro j hj
    simp only [at0, List.getElem?_drop]
    rw [List.getElem?_take_of_lt (by omega)]
  generalize ((d.take (y * r + r)).drop (y * r)) = row at hrow hat
  have hh4 : 0 < (if b ≤ 4 then halves (down 4) row else row).length := by
    split
    · rw [halves_length]; omega
    · omega
  have hh2 : 0 < (if b ≤ 2 then halves (down 2) (if b ≤ 4 then halves (down 4) row else row)
      else (if b ≤ 4 then halves (down 4) row else row)).length := by
    split
    · rw [halves_length]; omega
    · exact hh4
  rw [maybe_split E row (down 4) (by omega) ((b : Int) ≤ 4) (b ≤ 4) (by omega), ok_bind,
    maybe_split E _ (down 2) hh4 ((b : Int) ≤ 2) (b ≤ 2) (by omega), ok_bind,
    maybe_split E _ (down 1) hh2 ((b : Int) = 1) (b = 1) (by omega), ok_bind]
  have hl := splits_length b row hb
  have hx := splits_at b row
  unfold splits at hl hx
  dsimp only at hl hx
  generalize (if b = 1 then _ else _ : List UInt8) = out at hl hx
  have hle : w ≤ out.length := by rcases hb with rfl | rfl | rfl | rfl <;> omega
  have htake : pySlice out none (some (w : Int)) = out.take w := by
    have : pyBound out.length (w : Int) = w := by rw [pyBound, ite_eq_left (by omega)]; omega
    simp [pySlice, this]
  have hitems : (out.take w).map (fun u => UInt8.ofNat ((u.toNat &&& m) * f)) =
      (List.range w).map fun x => px d w r b m f (y * w + x) := by
    apply List.ext_getElem
    · simp; omega
    intro x hx1 hx2
    have hxw : x < w := by simpa using hx2
    have hxb : x * b < 8 * row.length ∧ x * b / 8 < r := by rcases hb with rfl | rfl | rfl | rfl <;> omega
    have he := hx x hb hxb.1
    rw [hat _ hxb.2] at he
    have hg : out[x]'(by omega) = at0 out x := by simp [at0, show x < out.length by omega]
    simp only [List.getElem_map, List.getElem_take, List.getElem_range]
    rw [hg, he, px_at _ _ _ _ _ _ _ _ hxw]
    rfl
  rw [htake, translate_table, ok_bind, hitems, done_slice _ _ _ _ (by omega) _ _ (by simp) (by simp [Int.add_mul]), Nat.succ_mul]
  rfl

/-! ## The two loops over the samples -/

/-- Where the original stands after `x` samples of row `y`. -/
theorem old_row (d : List UInt8) (w h r b m f : Nat) (hb : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8) (hm : m * f ≤ 255)
    (hr : r = (w * b + 7) / 8) (hd : h * r ≤ d.length) (y : Nat) (hy : y < h) (x : Nat) (hx : x < w) :
    y * w + x < h * w ∧ y * r + x * b / 8 < d.length := by
  have h1 : (y + 1) * w ≤ h * w := Nat.mul_le_mul_right w hy
  have h2 : (y + 1) * r ≤ h * r := Nat.mul_le_mul_right r hy
  rw [Nat.succ_mul] at h1 h2
  refine ⟨by omega, ?_⟩
  rcases hb with rfl | rfl | rfl | rfl <;> omega

theorem main : Prog.Statement := by
  intro F _ E d size bits colors scale hbits
  obtain ⟨width, height⟩ := size
  obtain ⟨b, hb, rfl⟩ : ∃ b : Nat, (b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8) ∧ bits = (b : Int) := by
    rcases hbits with rfl | rfl | rfl | rfl
    · exact ⟨1, by simp, rfl⟩
    · exact ⟨2, by simp, rfl⟩
    · exact ⟨4, by simp, rfl⟩
    · exact ⟨8, by simp, rfl⟩
  clear hbits
  unfold New.bits2byte Old.bits2byte
  dsimp only
  generalize width * colors = w
  by_cases hlim : E.get_configuration.image_maximum_buffer_size < w * height
  · simp only [hlim, if_true]
  simp only [hlim, if_false]
  have hshl : pyShl 1 (b : Int) = .ok ((2 ^ b : Nat) : Int) := by simp [pyShl]
  obtain ⟨m, hm1, hm2⟩ : ∃ m : Nat, ((2 ^ b : Nat) : Int) - 1 = (m : Int) ∧ 0 < m ∧ m ≤ 255 := by
    rcases hb with rfl | rfl | rfl | rfl
    · exact ⟨1, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨15, by decide⟩
    · exact ⟨255, by decide⟩
  obtain ⟨f, hf1, hf2⟩ : ∃ f : Nat, (if scale = true ∧ ¬(m : Int) = 0 then pyFloorDiv 255 (m : Int) else .ok 1 : Res Int) = .ok (f : Int) ∧ m * f ≤ 255 := by
    by_cases hs : scale = true ∧ ¬(m : Int) = 0
    · refine ⟨255 / m, ?_, Nat.mul_div_le _ _⟩
      rw [ite_eq_left hs, pyFloorDiv, ite_eq_right hs.2]
      exact congrArg _ (fdiv_nat 255 m)
    · exact ⟨1, by rw [ite_eq_right hs]; rfl, by omega⟩
  have hdiv : pyFloorDiv (w * (b : Int) + 7) 8 = .ok (Int.fdiv (w * (b : Int) + 7) 8) := rfl
  simp only [hshl, hm1, hdiv, hf1, ok_bind, pure_eq_ok]
  generalize hR : Int.fdiv (w * (b : Int) + 7) 8 = R
  generalize hP : (if len d < height * R then _ else _ : List String × List UInt8) = P
  have hlen : height * R ≤ len P.2 := by
    rw [← hP]
    split
    · simp [pyRepeat, len]; omega
    · simpa using by omega
  clear hP
  obtain ⟨said, D⟩ := P
  dsimp only at hlen ⊢
  by_cases hn : 0 ≤ w * height
  case neg =>
    have h1 : filled (w * height) (0 : UInt8) = .error .value := by simp [filled, hn]
    rw [ite_eq_right (by omega), h1]
    rfl
  have hfill : filled (w * height) (0 : UInt8) = .ok (List.replicate (w * height).toNat 0) := by simp [filled, hn]
  simp only [hfill, ok_bind]
  by_cases hh : height ≤ 0
  · have h0 : pyRange 0 height = [] := by simp [pyRange, hh]
    rw [ite_eq_right (by omega), h0]
    rfl
  have hw : 0 ≤ w := by
    rcases Int.lt_or_le w 0 with h | h
    · have := Int.mul_neg_of_neg_of_pos h (by omega : 0 < height); omega
    · exact h
  obtain ⟨W, rfl⟩ := Int.eq_ofNat_of_zero_le hw
  obtain ⟨H, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ height)
  obtain ⟨r, hr, rfl⟩ : ∃ r : Nat, r = (W * b + 7) / 8 ∧ R = (r : Int) := by
    refine ⟨_, rfl, ?_⟩
    rw [← hR, show ((W : Int) * (b : Int) + 7) = ((W * b + 7 : Nat) : Int) by simp]
    exact fdiv_nat _ 8
  have hD : H * r ≤ D.length := by
    have : ((H * r : Nat) : Int) ≤ (D.length : Int) := by simpa [len] using hlen
    omega
  have hN : ((W : Int) * (H : Int)).toNat = H * W := by
    rw [show ((W : Int) * (H : Int)) = ((H * W : Nat) : Int) by simp [Int.mul_comm]]; rfl
  rw [hN, ← done_zero (px D W r b m f)]
  clear hR hlen hn hfill hh hw hdiv hf1 hlim
  have hq : ∀ y x : Nat, x < W → px D W r b m f (y * W + x) = smp m f (D[y * r + x * b / 8]?.getD 0) (8 - b - x * b % 8) :=
    fun y x h => px_at D W r b m f y x h
  -- The loop of the original leaves the finished buffer.
  rw [fold_range _ _ (fun y => (if y = 0 then 0 else ((y * r : Nat) : Int) - (if W * b % 8 = 0 then 0 else 1),
      if y = 0 then 8 - (b : Int) else 8 - (b : Int) - ((W * b % 8 : Nat) : Int), done (px D W r b m f) (H * W) (y * W))) H (by simp)
    (by
      intro y hy
      have hin := old_row D W H r b m f hb hf2 hr hD y hy
      dsimp only
      rw [fold_range _ _ (fun x => (done (px D W r b m f) (H * W) (y * W + x), 8 - (b : Int) - ((x * b % 8 : Nat) : Int),
          ((y * r + x * b / 8 : Nat) : Int))) W
        (by
          rw [old_start b W y r hb]
          simp)
        (by
          intro x hx
          obtain ⟨h1, h2⟩ := hin x hx
          dsimp only
          rw [pyGet_nat D _ h2 _ rfl, ok_bind, ← bind_assoc, read_smp m f hf2 _ (8 - b - x * b % 8) _ (bit_nat b x hb), ok_bind, ← hq y x hx,
            done_set _ _ _ h1 _ (by simp [Int.add_comm]), ok_bind, old_next b x _ hb]
          rfl)]
      simp only [ok_bind]
      rw [old_end b W y r hb hr, Nat.succ_mul y W]
      rfl)]
  simp only [ok_bind]
  by_cases hbig : 8 ≤ (H : Int) ∧ 32 ≤ (W : Int) ∧ 4096 ≤ (W : Int) * (H : Int)
  case neg =>
    rw [ite_eq_right hbig]
    rw [fold_range _ _ (fun y => (((y * r : Nat) : Int) - 1, done (px D W r b m f) (H * W) (y * W))) H (by simp)
      (by
        intro y hy
        have hin := old_row D W H r b m f hb hf2 hr hD y hy
        dsimp only
        rw [fold_range _ _ (fun x => (if x = 0 then 0 else 8 - (b : Int) - (((x - 1) * b % 8 : Nat) : Int),
            if x = 0 then ((y * r : Nat) : Int) - 1 else ((y * r + (x - 1) * b / 8 : Nat) : Int),
            done (px D W r b m f) (H * W) (y * W + x))) W (by simp)
          (by
            intro x hx
            obtain ⟨h1, h2⟩ := hin x hx
            dsimp only
            rw [new_next b x _ hb]
            dsimp only
            rw [pyGet_nat D _ h2 _ rfl, ok_bind, ← bind_assoc, read_smp m f hf2 _ (8 - b - x * b % 8) _ rfl, ok_bind, ← hq y x hx,
              done_set _ _ _ h1 _ (by simp [Int.add_comm]), ok_bind, ← bit_nat b x hb]
            rfl)]
        simp only [ok_bind]
        rw [new_end b W y r hb hr, Nat.succ_mul y W])]
    rfl
  rw [ite_eq_left hbig]
  rw [unpack_rows E D W H r b m f hb hf2 hr hD (by omega) hshl hm1]
  rfl
