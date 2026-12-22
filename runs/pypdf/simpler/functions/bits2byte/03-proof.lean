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

/-! ## Tables -/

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

theorem slice_nat (xs : List UInt8) (a n : Nat) (h : a + n ≤ xs.length) (i j : Int) (hi : i = (a : Int)) (hj : j = ((a + n : Nat) : Int)) :
    pySlice xs (some i) (some j) = (xs.take (a + n)).drop a := by
  subst hi hj
  have h1 : pyBound xs.length (a : Int) = a := by rw [pyBound, ite_eq_left (by omega)]; omega
  have h2 : pyBound xs.length ((a + n : Nat) : Int) = a + n := by rw [pyBound, ite_eq_left (by omega)]; omega
  simp only [pySlice, h1, h2]

/-! ## A buffer that fills up in steps -/

/-- `n` bytes. Those that `P` picks are done, the others are still 0. -/
def part (q : Nat → UInt8) (n : Nat) (P : Nat → Bool) : List UInt8 := (List.range n).map fun i => if P i then q i else 0

theorem part_none (q : Nat → UInt8) (n : Nat) (P : Nat → Bool) (h : ∀ i, i < n → P i = false) : part q n P = List.replicate n 0 := by
  apply List.ext_getElem
  · simp [part]
  intro i h1 h2
  have : i < n := by simpa [part] using h1
  simp [part, h i this]

theorem part_all (q : Nat → UInt8) (n : Nat) (P : Nat → Bool) (h : ∀ i, i < n → P i = true) : part q n P = done q n n := by
  simp only [part, done, Nat.sub_self, List.replicate_zero, List.append_nil]
  apply List.map_congr_left
  intro i hi
  simp [h i (List.mem_range.1 hi)]

theorem part_congr (q : Nat → UInt8) (n : Nat) (P Q : Nat → Bool) (h : ∀ i, i < n → P i = Q i) : part q n P = part q n Q := by
  apply List.map_congr_left
  intro i hi
  simp [h i (List.mem_range.1 hi)]

/-- Assigning the right bytes to a stepped slice gets its positions done. -/
theorem part_step (q : Nat → UInt8) (n : Nat) (P : Nat → Bool) (lo hi p c : Nat) (hp : 0 < p) (hhi : hi ≤ n) (hlo : lo < hi)
    (hc : c = (hi - lo + p - 1) / p) (i j s : Int) (ei : i = (lo : Int)) (ej : j = (hi : Int)) (es : s = (p : Int)) :
    pySetAnyStepBytes (part q n P) (some i) (some j) s ((List.range c).map fun x => q (lo + x * p)) =
      .ok (part q n fun i => P i || onStep lo hi p i) := by
  subst ei ej es
  have hl : (part q n P).length = n := by simp [part]
  have h1 : pyStart n (some (lo : Int)) = lo := by simp only [pyStart, pyBound]; rw [ite_eq_left (by omega)]; omega
  have h2 : pyStop n (some (hi : Int)) = hi := by simp only [pyStop, pyBound]; rw [ite_eq_left (by omega)]; omega
  have hc0 : 0 < c := by rw [hc]; exact Nat.div_pos (by omega) hp
  have hne : ((List.range c).map fun x => q (lo + x * p)) ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hin : ∀ i, onStep lo hi p i = true → lo + (i - lo) / p * p = i ∧ (i - lo) / p < c := by
    intro i h
    simp only [onStep, decide_eq_true_eq] at h
    obtain ⟨h3, h4, h5⟩ := h
    have h6 := Nat.div_add_mod (i - lo) p
    rw [h5, Nat.mul_comm] at h6
    refine ⟨by omega, ?_⟩
    rw [hc, Nat.div_lt_iff_lt_mul hp]
    have h7 : hi - lo + p - 1 < ((hi - lo + p - 1) / p + 1) * p := by
      rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ _ hp
    rw [Nat.succ_mul] at h7
    omega
  rw [pySetAnyStepBytes, ite_eq_right (by omega)]
  by_cases h1p : p = 1
  · subst h1p
    have hcv : c = hi - lo := by rw [hc]; simp
    rw [ite_eq_left (by rfl), pySliceSet, hl, h1, h2, Nat.max_eq_right (by omega)]
    congr 1
    apply List.ext_getElem
    · simp [part, hcv]; omega
    intro i h3 h4
    have hi' : i < n := by simpa [part] using h4
    simp only [part, List.getElem_append, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range, List.length_append,
      List.length_take, List.length_map, List.length_range, onStep, Nat.mod_one, and_true]
    split
    · split
      · rename_i h5 h6
        have : ¬ lo ≤ i := by omega
        simp [this]
      · rename_i h5 h6
        have h7 : lo ≤ i ∧ i < hi := by omega
        have h8 : lo + (i - min lo n) = i := by omega
        simp [h7, h8]
    · rename_i h5
      have h7 : ¬ i < hi := by omega
      have h8 : hi + (i - (min lo n + c)) = i := by omega
      simp [h7, h8]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), pySetStepBytes, ite_eq_right hne, pySetStep, hl, h1, h2]
    simp only [Int.toNat_natCast, List.length_map, List.length_range]
    rw [ite_eq_left hc]
    congr 1
    apply List.ext_getElem
    · simp [part]
    intro i h3 h4
    have hi' : i < n := by simpa [part] using h4
    simp only [part, List.getElem_map, List.getElem_zipIdx, List.getElem_range, Nat.zero_add]
    by_cases hs : onStep lo hi p i = true
    · obtain ⟨h5, h6⟩ := hin i hs
      simp [hs, h6, h5]
    · simp [hs]

/-- Position `i` is sample `k` of one of the bytes of row `y`. -/
theorem onStep_row (w y k p i : Nat) (hw : 0 < w) (hk : k < p) (hkw : k < w) (hpos : 0 < p) :
    onStep (y * w + k) (y * w + w) p i = decide (i / w = y ∧ i % w % p = k) := by
  simp only [onStep]
  apply decide_eq_decide.2
  have h1 := Nat.div_add_mod i w
  have h2 := Nat.mod_lt i hw
  rw [Nat.mul_comm] at h1
  constructor
  · rintro ⟨h3, h4, h5⟩
    have hy : i / w = y := by
      apply Nat.div_eq_of_lt_le
      · omega
      · rw [Nat.succ_mul]; omega
    refine ⟨hy, ?_⟩
    rw [hy] at h1
    have h6 := Nat.div_add_mod (i - (y * w + k)) p
    rw [h5] at h6
    have h7 : i % w = k + p * ((i - (y * w + k)) / p) := by omega
    rw [h7, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
  · rintro ⟨rfl, h4⟩
    have h6 := Nat.div_add_mod (i % w) p
    rw [h4] at h6
    refine ⟨by omega, by omega, ?_⟩
    have h7 : i - (i / w * w + k) = p * (i % w / p) := by omega
    rw [h7, Nat.mul_mod_right]

theorem byte_table (m f s : Nat) (hm : m * f ≤ 255) (z : Int) (hz : z = (s : Int)) :
    List.mapM (m := Res) (fun value => (do
      let u ← pyShr value z
      let v ← toByte ((pyAnd u (m : Int)) * (f : Int))
      pure v)) (pyRange 0 256) = .ok (table fun v => UInt8.ofNat (((v / 2 ^ s) &&& m) * f)) := by
  subst hz
  apply mapM_table
  intro v _
  have h : pyShr (v : Int) (s : Int) = .ok ((v / 2 ^ s : Nat) : Int) := by
    simp only [pyShr]
    rw [ite_eq_right (by omega), Int.toNat_natCast, show ((2 : Int) ^ s) = ((2 ^ s : Nat) : Int) by simp, fdiv_nat]
  rw [h, ok_bind, toByte_smp m f hm]

theorem unpack_rows {F : Type} [Flt F] (E : Ext F) (d : List UInt8) (w h r b m f : Nat) (hb : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8)
    (hm : m * f ≤ 255) (hr : r = (w * b + 7) / 8) (hd : h * r ≤ d.length) (hw : 8 ≤ w)
    (hshl : pyShl 1 (b : Int) = .ok ((2 ^ b : Nat) : Int)) (hmask : ((2 ^ b : Nat) : Int) - 1 = (m : Int)) :
    New._unpack_rows E d (w : Int) (h : Int) (b : Int) (f : Int) = .ok (done (px d w r b m f) (h * w) (h * w)) := by
  obtain ⟨p, hp, hpb⟩ : ∃ p : Nat, pyFloorDiv 8 (b : Int) = .ok (p : Int) ∧ p * b = 8 := by
    rcases hb with rfl | rfl | rfl | rfl
    · exact ⟨8, by rfl, rfl⟩
    · exact ⟨4, by rfl, rfl⟩
    · exact ⟨2, by rfl, rfl⟩
    · exact ⟨1, by rfl, rfl⟩
  have hp0 : 0 < p ∧ p ≤ 8 := by rcases hb with rfl | rfl | rfl | rfl <;> omega
  have hfill : filled ((w : Int) * (h : Int)) (0 : UInt8) = .ok (part (px d w r b m f) (h * w) fun i => decide (i % w % p < 0)) := by
    rw [part_none _ _ _ (by simp), show ((w : Int) * (h : Int)) = ((h * w : Nat) : Int) by simp [Int.mul_comm], filled, ite_eq_left (by omega)]
    rfl
  have hdiv : pyFloorDiv ((w : Int) * (b : Int) + 7) 8 = .ok (r : Int) := by
    rw [show ((w : Int) * (b : Int) + 7) = ((w * b + 7 : Nat) : Int) by simp, hr]
    exact congrArg _ (fdiv_nat _ 8)
  unfold New._unpack_rows
  simp only [hshl, ok_bind, hmask, hfill, hdiv, hp]
  rw [fold_range _ _ (fun k => part (px d w r b m f) (h * w) fun i => decide (i % w % p < k)) p rfl]
  · rw [ok_bind, part_all _ _ _ (by intro i _; simpa using Nat.mod_lt _ hp0.1)]
    rfl
  intro k hk
  have hshift : (8 : Int) - (b : Int) * ((k : Int) + 1) = ((8 - b - k * b : Nat) : Int) := by
    rcases hb with rfl | rfl | rfl | rfl <;> omega
  rw [byte_table m f (8 - b - k * b) hm _ hshift, ok_bind]
  have hcount : pyFloorDiv ((w : Int) - (k : Int) + (p : Int) - 1) (p : Int) = .ok (((w - k + p - 1) / p : Nat) : Int) := by
    rw [pyFloorDiv, ite_eq_right (by omega), show (w : Int) - (k : Int) + (p : Int) - 1 = ((w - k + p - 1 : Nat) : Int) by omega, fdiv_nat]
  rw [hcount, ok_bind]
  generalize hc : (w - k + p - 1) / p = c
  have hcr : c ≤ r ∧ ∀ x, x < c → k + x * p < w := by
    constructor
    · rcases hb with rfl | rfl | rfl | rfl <;> (obtain rfl : p = _ := (Nat.eq_div_of_mul_eq_left (by omega) hpb)) <;> omega
    · intro x hx
      rw [← hc, Nat.lt_div_iff_mul_lt hp0.1] at hx
      have := Nat.mul_comm x p
      omega
  rw [fold_range _ _ (fun y => part (px d w r b m f) (h * w) fun i => decide (i % w % p < k) || decide (i / w < y ∧ i % w % p = k)) h
    (part_congr _ _ _ _ (by intro i _; simp))]
  · rw [ok_bind]
    congr 1
    apply part_congr
    intro i hi
    have : i / w < h := (Nat.div_lt_iff_lt_mul (by omega)).2 hi
    rw [← Bool.decide_or]
    apply decide_eq_decide.2
    omega
  intro y hy
  have h1 : (y + 1) * w ≤ h * w := Nat.mul_le_mul_right w hy
  have h2 : (y + 1) * r ≤ h * r := Nat.mul_le_mul_right r hy
  rw [Nat.succ_mul] at h1 h2
  rw [slice_nat d (y * r) c (by omega) _ _ (by simp) (by simp), translate_table, ok_bind]
  have hitems : ((d.take (y * r + c)).drop (y * r)).map (fun u => UInt8.ofNat (((u.toNat / 2 ^ (8 - b - k * b)) &&& m) * f)) =
      (List.range c).map fun x => px d w r b m f (y * w + k + x * p) := by
    apply List.ext_getElem
    · simp; omega
    intro x hx1 hx2
    have hxc : x < c := by simpa using hx2
    have hb8 : (k + x * p) * b = k * b + 8 * x := by rw [Nat.add_mul, Nat.mul_assoc, hpb]; omega
    have hkb : k * b < 8 := by rw [← hpb]; exact (Nat.mul_lt_mul_right (by rcases hb with rfl | rfl | rfl | rfl <;> omega)).2 hk
    simp only [List.getElem_map, List.getElem_drop, List.getElem_take, List.getElem_range]
    rw [Nat.add_assoc, px_at _ _ _ _ _ _ _ _ (hcr.2 x hxc), hb8, show (k * b + 8 * x) / 8 = x by omega, show (k * b + 8 * x) % 8 = k * b by omega]
    have hlt : y * r + x < d.length := by omega
    simp only [List.getElem?_eq_getElem hlt, Option.getD_some]
    rfl
  rw [hitems, part_step _ _ _ (y * w + k) (y * w + w) p c hp0.1 (by omega) (by omega)
    (by rw [← hc]; congr 1; omega) _ _ _ (by simp) (by simp [Int.add_mul]) rfl, ok_bind]
  rw [pure_eq_ok]
  congr 1
  apply part_congr
  intro i _
  rw [onStep_row w y k p i (by omega) hk (by omega) hp0.1, Bool.or_assoc]
  congr 1
  rw [← Bool.decide_or]
  apply decide_eq_decide.2
  omega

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
