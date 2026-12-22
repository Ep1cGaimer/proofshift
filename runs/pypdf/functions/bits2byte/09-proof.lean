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
    · have h3 : onStep 1 (2 * n) 2 i = false := by
        simp only [onStep, decide_eq_false_iff_not]; show ¬(1 ≤ i ∧ i < 2 * n ∧ (i - 1) % 2 = 0); omega
      simp [hi, hi', h2, h3, List.getElem?_zipIdx, List.getElem?_map]
    · have h3 : onStep 1 (2 * n) 2 i = true := by
        simp only [onStep, decide_eq_true_eq]; show (1 ≤ i ∧ i < 2 * n ∧ (i - 1) % 2 = 0); omega
      have h4 : (i - 1) / 2 = i / 2 := by omega
      have h5 : i / 2 < ys.length := by omega
      simp [hi, hi', h2, h3, h4, h5, List.getElem?_zipIdx, List.getElem?_map]
  · have hi' : ¬ i < xs.length := by omega
    simp [hi, hi', List.getElem?_zipIdx, List.getElem?_map]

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
  have h1 : ∀ n : Nat, n < 256 → (pyShr (n : Int) (w : Int) >>= fun u => toByte u) = .ok (UInt8.ofNat (n / 2 ^ w)) := by
    intro n hn
    apply of_chk
    revert n
    rcases hw with rfl | rfl | rfl <;> decide +kernel
  have h2 : ∀ n : Nat, n < 256 → (pyShl 1 (w : Int) >>= fun u => toByte (pyAnd (n : Int) (u - 1))) = .ok (UInt8.ofNat (n % 2 ^ w)) := by
    intro n hn
    apply of_chk
    revert n
    rcases hw with rfl | rfl | rfl <;> decide +kernel
  have h0 : filled ((2 : Int) * len d) (0 : UInt8) = .ok (List.replicate (2 * d.length) 0) := by
    have e : (2 : Int) * len d = ((2 * d.length : Nat) : Int) := by simp [len]
    rw [e, filled, if_pos (Int.natCast_nonneg _), Int.toNat_natCast]
  unfold New._split_bytes
  simp only [pure_eq_ok, bind_ok_right]
  rw [h0, ok_bind, table_ok _ _ h1, ok_bind, translate_ok, ok_bind]
  have h3 := table_ok (fun value => pyShl 1 (w : Int) >>= fun u => toByte (pyAnd value (u - 1))) (fun n => UInt8.ofNat (n % 2 ^ w)) h2
  simp only [h3, ok_bind, translate_ok, bind_ok_right]
  exact set_both d (hi w) (lo w)


/-! The samples of the new version -/

def newSamples {F : Type} [Flt F] (E : Ext F) (samples : List UInt8) (bits mask factor : Int) : Res (List UInt8) := do
    let st'9 ← List.foldlM (m := NL.Res) (fun st'8 width => do
        let samples := st'8
        let st'11 ← (if bits ≤ width then do
            let u'10 ← New._split_bytes E samples width
            let samples : (List UInt8) := u'10
            pure (samples)
          else do
            pure (samples))
        let samples := st'11
        pure (samples)) (samples) ([((4 : Int), (2 : Int), (1 : Int)).1, ((4 : Int), (2 : Int), (1 : Int)).2.1, ((4 : Int), (2 : Int), (1 : Int)).2.2] : (List Int))
    let samples := st'9
    let st'15 ← (if ¬(factor = (1 : Int)) then do
        let u'13 ← List.mapM (m := NL.Res) (fun value => (do
          let u'12 ← NL.toByte ((NL.pyAnd value mask) * factor)
          pure u'12)) (NL.pyRange (0 : Int) (256 : Int))
        let u'14 ← NL.pyTranslate samples u'13
        let samples : (List UInt8) := u'14
        pure (samples)
      else do
        pure (samples))
    pure st'15

/-- What the halving passes leave of one byte. -/
def halves (w : Nat) (v : UInt8) : List UInt8 :=
  if w = 8 then [v] else if w = 4 then [hi 4 v, lo 4 v]
  else if w = 2 then [hi 4 v, lo 4 v].flatMap fun v => [hi 2 v, lo 2 v]
  else ([hi 4 v, lo 4 v].flatMap fun v => [hi 2 v, lo 2 v]).flatMap fun v => [hi 1 v, lo 1 v]

theorem halves_ok {F : Type} [Flt F] (E : Ext F) (d : List UInt8) (w : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) :
    List.foldlM (m := Res) (fun st width => if (w : Int) ≤ width then New._split_bytes E st width else .ok st) d [4, 2, 1]
      = .ok (d.flatMap (halves w)) := by
  have s4 := fun d => split_ok E d 4 (by omega)
  have s2 := fun d => split_ok E d 2 (by omega)
  have s1 := fun d => split_ok E d 1 (by omega)
  simp only [Int.cast_ofNat_Int] at s4 s2 s1
  rcases hw with rfl | rfl | rfl | rfl
  · simp [foldlM_cons, s4, s2, s1, List.flatMap_assoc]; rfl
  · simp [foldlM_cons, s4, s2, List.flatMap_assoc]; rfl
  · simp [foldlM_cons, s4]; rfl
  · have e : halves 8 = fun v => [v] := rfl
    simp [foldlM_cons, e]

theorem samples_ok {F : Type} [Flt F] (E : Ext F) (d : List UInt8) {w k f : Nat} (h : Good w k f) :
    newSamples E d w (((2 ^ w : Nat) : Int) - 1) f = .ok (d.flatMap fun v => (List.range k).map (G w f v)) := by
  have hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8 := by unfold Good at h; omega
  have h0 := halves_ok E d w hw
  have h1 : ∀ n : Nat, n < 256 → toByte (pyAnd (n : Int) (((2 ^ w : Nat) : Int) - 1) * (f : Int)) = .ok (UInt8.ofNat ((n % 2 ^ w) * f)) := by
    intro n hn
    apply of_chk
    revert n
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      decide +kernel
  have h2 : ∀ v : UInt8, (if f = 1 then halves w v else (halves w v).map fun b => UInt8.ofNat ((b.toNat % 2 ^ w) * f)) = (List.range k).map (G w f v) := by
    apply byte_all
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      decide +kernel
  unfold newSamples
  simp only [pure_eq_ok, bind_ok_right]
  rw [h0, ok_bind]
  by_cases hf : f = 1
  · subst hf
    simp only [if_true] at h2
    rw [if_neg (by simp), funext h2]
  · have hf' : ¬ ((f : Int) = 1) := by omega
    simp only [hf, if_false] at h2
    rw [if_pos hf', table_ok _ _ h1, ok_bind, translate_ok, List.map_flatMap]
    simp only [h2]

/-! The picture that both versions build -/

def row (g : UInt8 → Nat → UInt8) (D : List UInt8) (b s k y : Nat) : List UInt8 :=
  (List.range s).map fun x => g (D.getD (y * b + x / k) 0) (x % k)

def img (g : UInt8 → Nat → UInt8) (D : List UInt8) (b s k h : Nat) : List UInt8 := (List.range h).flatMap (row g D b s k)

theorem row_length (g D b s k y) : (row g D b s k y).length = s := by simp [row]

theorem img_succ (g D b s k h) : img g D b s k (h + 1) = img g D b s k h ++ row g D b s k h := by
  simp [img, List.range_succ]

theorem img_length (g D b s k h) : (img g D b s k h).length = h * s := by
  induction h with
  | zero => simp [img]
  | succ h ih => rw [img_succ, List.length_append, ih, row_length, Nat.succ_mul]

/-! The row loop of the new version -/

def rowStep (samples : List UInt8) (S U : Int) (st'17 : List UInt8) (y : Int) : List UInt8 :=
  let byte_buffer := st'17
  let start : Int := (y * U)
  let byte_buffer : (List UInt8) := (NL.pySliceSet byte_buffer (some (y * S)) (some ((y + (1 : Int)) * S)) (NL.pySlice samples (some start) (some (start + S))))
  (byte_buffer)

theorem bound_nat (n i : Nat) : pyBound n (i : Int) = min i n := by simp [pyBound]

theorem slice_nat (xs : List UInt8) (a c : Nat) (h : a + c ≤ xs.length) :
    pySlice xs (some (a : Int)) (some ((a : Int) + (c : Int))) = (xs.drop a).take c := by
  have e : (a : Int) + (c : Int) = ((a + c : Nat) : Int) := by omega
  simp only [pySlice, e, bound_nat]
  rw [Nat.min_eq_left h, Nat.min_eq_left (by omega), List.drop_take]
  congr 1; omega

theorem set_row (A R : List UInt8) (r s y : Nat) (hA : A.length = y * s) (hr : s ≤ r) :
    pySliceSet (A ++ List.replicate r 0) (some ((y : Int) * (s : Int))) (some (((y : Int) + 1) * (s : Int))) R =
      A ++ R ++ List.replicate (r - s) 0 := by
  have e1 : (y : Int) * (s : Int) = ((A.length : Nat) : Int) := by rw [hA]; simp
  have e2 : ((y : Int) + 1) * (s : Int) = ((A.length + s : Nat) : Int) := by rw [hA, Int.add_mul]; simp
  simp only [pySliceSet, pyStart, pyStop, e1, e2, bound_nat, List.length_append, List.length_replicate]
  rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]
  simp [List.drop_append]

theorem row_samples (g : UInt8 → Nat → UInt8) (D : List UInt8) (b s k h y : Nat) (hk : 0 < k) (hs : s ≤ b * k)
    (hD : h * b ≤ D.length) (hy : y < h) :
    (((D.take (h * b)).flatMap fun v => (List.range k).map (g v)).drop (y * (b * k))).take s = row g D b s k y := by
  have hyb : y * b + b ≤ h * b := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right b hy
  apply List.ext_getElem?
  intro x
  by_cases hx : x < s
  · have hxk : x / k < b := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have hl : (D.take (h * b)).length = h * b := by simp [hD]
    have hin : y * (b * k) + x < (D.take (h * b)).length * k := by
      rw [hl]
      have := Nat.mul_le_mul_right k hyb
      rw [Nat.add_mul, Nat.mul_assoc] at this
      omega
    rw [List.getElem?_take, if_pos hx, List.getElem?_drop, flat_get g k hk _ _ hin]
    have e1 : (y * (b * k) + x) / k = y * b + x / k := by
      rw [← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.add_comm]
    have e2 : (y * (b * k) + x) % k = x % k := by
      rw [← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_mod_self_right]
    have hlt : y * b + x / k < h * b := by omega
    rw [e1, e2]
    simp [row, hx, List.getElem?_take, hlt]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by rw [row_length]; omega)]

theorem new_rows (g : UInt8 → Nat → UInt8) (D : List UInt8) (b s k h : Nat) (hk : 0 < k) (hs : s ≤ b * k)
    (hD : h * b ≤ D.length) (y : Nat) (hy : y ≤ h) :
    ((List.range y).map (fun n : Nat => (n : Int))).foldl
      (rowStep ((D.take (h * b)).flatMap fun v => (List.range k).map (g v)) (s : Int) ((b * k : Nat) : Int))
      (List.replicate (h * s) 0) = img g D b s k y ++ List.replicate ((h - y) * s) 0 := by
  induction y with
  | zero => simp [img]
  | succ y ih =>
    have hr : s ≤ (h - y) * s := Nat.le_mul_of_pos_left s (by omega)
    have hyb : y * b + b ≤ h * b := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right b hy
    rw [List.range_succ, List.map_append, List.foldl_append, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, rowStep]
    rw [set_row _ _ _ s y (img_length ..) hr]
    have e : (y : Int) * ((b * k : Nat) : Int) = ((y * (b * k) : Nat) : Int) := by simp
    rw [e, slice_nat, row_samples g D b s k h y hk hs hD hy, img_succ]
    · congr 2
      rw [show h - y = (h - (y + 1)) + 1 by omega, Nat.succ_mul]; omega
    · rw [flat_length]
      have := Nat.mul_le_mul_right k hyb
      rw [Nat.add_mul, Nat.mul_assoc] at this
      simp [hD]; omega

/-! The loops of the old version -/

def inner (data : List UInt8) (y samples_per_row bits mask factor : Int) (st'11 : List UInt8 × Int × Int) (x : Int) : Res (List UInt8 × Int × Int) := do
            let byte_buffer := st'11.1
            let bit := st'11.2.1
            let data_index := st'11.2.2
            let u'13 ← NL.pyGet data data_index
            let u'14 ← NL.pyShr (NL.byteInt u'13) bit
            let u'15 ← NL.toByte ((NL.pyAnd u'14 mask) * factor)
            let value_2 : UInt8 := u'15
            let u'16 ← NL.pyModify byte_buffer (x + (y * samples_per_row)) (fun cell'3 => pure value_2)
            let byte_buffer : (List UInt8) := u'16
            let bit : Int := (bit - bits)
            let st'17 := (if bit < (0 : Int) then
                let data_index : Int := (data_index + (1 : Int))
                let bit : Int := ((8 : Int) - bits)
                (data_index, bit)
              else
                (data_index, bit))
            let data_index := st'17.1
            let bit := st'17.2
            pure (byte_buffer, bit, data_index)

theorem get_nat (D : List UInt8) (i : Nat) (h : i < D.length) : pyGet D (i : Int) = .ok (D.getD i 0) := by
  simp [pyGet, pyPos, h]

theorem modify_mid (L T : List UInt8) (c v : UInt8) (i : Int) (h : i = (L.length : Int)) :
    pyModify (L ++ c :: T) i (fun _ => .ok v) = .ok (L ++ v :: T) := by
  subst h
  have : (L.length : Int) < (L.length : Int) + ((T.length : Int) + 1) := by omega
  simp [pyModify, pyPos, this]

theorem inner_step {w k f : Nat} (hg : Good w k f) (D L : List UInt8) (r x y s i0 : Nat) (hL : L.length = y * s + x)
    (hr : 0 < r) (hi : i0 + x / k < D.length) :
    inner D y s w (((2 ^ w : Nat) : Int) - 1) f (L ++ List.replicate r 0, 8 - (w : Int) - (w : Int) * ((x % k : Nat) : Int), ((i0 + x / k : Nat) : Int)) x
      = .ok (L ++ [G w f (D.getD (i0 + x / k) 0) (x % k)] ++ List.replicate (r - 1) 0,
          8 - (w : Int) - (w : Int) * (((x + 1) % k : Nat) : Int), ((i0 + (x + 1) / k : Nat) : Int)) := by
  have hk : 0 < k := by unfold Good at hg; omega
  obtain ⟨u, h1, h2⟩ := sample_ok hg (D.getD (i0 + x / k) 0) (x % k) (Nat.mod_lt _ hk)
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have h3 := modify_mid L (List.replicate r' 0) 0 (G w f (D.getD (i0 + x / k) 0) (x % k)) ((x : Int) + (y : Int) * (s : Int))
    (by rw [hL]; simp; omega)
  simp only [inner, pure_eq_ok, List.replicate_succ]
  rw [get_nat _ _ hi, ok_bind, h1, ok_bind, h2, ok_bind, h3, ok_bind]
  congr 1
  refine Prod.ext (by simp) ?_
  unfold Good at hg
  rcases hg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    (dsimp only; split <;> refine Prod.ext ?_ ?_ <;> dsimp only <;> omega)

theorem inner_loop {w k f : Nat} (hg : Good w k f) (D A : List UInt8) (r y s i0 : Nat) (hA : A.length = y * s) (hr : s ≤ r)
    (hi : ∀ x, x < s → i0 + x / k < D.length) (x : Nat) (hx : x ≤ s) :
    List.foldlM (m := Res) (inner D y s w (((2 ^ w : Nat) : Int) - 1) f) (A ++ List.replicate r 0, 8 - (w : Int), (i0 : Int))
      ((List.range x).map (fun n : Nat => (n : Int)))
      = .ok (A ++ ((List.range x).map fun x => G w f (D.getD (i0 + x / k) 0) (x % k)) ++ List.replicate (r - x) 0,
          8 - (w : Int) - (w : Int) * ((x % k : Nat) : Int), ((i0 + x / k : Nat) : Int)) := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [List.range_succ, List.map_append, List.foldlM_append, ih (by omega), ok_bind]
    simp only [List.map_cons, List.map_nil, foldlM_cons, foldlM_nil, bind_ok_right]
    rw [inner_step hg D _ (r - x) x y s i0 (by simp [hA]) (by omega) (hi x (by omega))]
    simp [Nat.sub_sub]

def outer (data : List UInt8) (samples_per_row bits mask factor : Int) (st'8 : Int × Int × List UInt8) (y : Int) : Res (Int × Int × List UInt8) := do
        let data_index := st'8.1
        let bit := st'8.2.1
        let byte_buffer := st'8.2.2
        let st'10 := (if ¬(bit = ((8 : Int) - bits)) then
            let data_index : Int := (data_index + (1 : Int))
            let bit : Int := ((8 : Int) - bits)
            (data_index, bit)
          else
            (data_index, bit))
        let data_index := st'10.1
        let bit := st'10.2
        let st'12 ← List.foldlM (m := NL.Res) (inner data y samples_per_row bits mask factor) (byte_buffer, bit, data_index) (NL.pyRange (0 : Int) samples_per_row)
        let byte_buffer := st'12.1
        let bit := st'12.2.1
        let data_index := st'12.2.2
        pure (data_index, bit, byte_buffer)

theorem outer_loop {w k f : Nat} (hg : Good w k f) (D : List UInt8) (b s h : Nat) (hb : b = (s * w + 7) / 8)
    (hD : h * b ≤ D.length) (y : Nat) (hy : y ≤ h) :
    ∃ idx bit : Int, List.foldlM (m := Res) (outer D s w (((2 ^ w : Nat) : Int) - 1) f) (0, 8 - (w : Int), List.replicate (h * s) 0)
        ((List.range y).map (fun n : Nat => (n : Int)))
        = .ok (idx, bit, img (G w f) D b s k y ++ List.replicate ((h - y) * s) 0) ∧
      (if ¬(bit = 8 - (w : Int)) then idx + 1 else idx) = ((y * b : Nat) : Int) := by
  induction y with
  | zero => exact ⟨0, 8 - (w : Int), by simp [img], by simp⟩
  | succ y ih =>
    obtain ⟨idx, bit, run, inv⟩ := ih (by omega)
    have hr : s ≤ (h - y) * s := Nat.le_mul_of_pos_left s (by omega)
    have hyb : y * b + b ≤ h * b := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right b hy
    have hst : (if ¬(bit = 8 - (w : Int)) then (idx + 1, 8 - (w : Int)) else (idx, bit)) = (((y * b : Nat) : Int), 8 - (w : Int)) := by
      by_cases hc : bit = 8 - (w : Int)
      · simp only [hc, not_true_eq_false, if_false] at inv ⊢; rw [inv]
      · simp only [hc, not_false_eq_true, if_true] at inv ⊢; rw [inv]
    have hcol : ∀ x, x < s → y * b + x / k < D.length := by
      intro x hx
      have : x / k < b := by
        unfold Good at hg
        rcases hg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
      omega
    have pass : outer D s w (((2 ^ w : Nat) : Int) - 1) f (idx, bit, img (G w f) D b s k y ++ List.replicate ((h - y) * s) 0) (y : Int)
        = .ok (((y * b + s / k : Nat) : Int), 8 - (w : Int) - (w : Int) * ((s % k : Nat) : Int),
            img (G w f) D b s k (y + 1) ++ List.replicate ((h - (y + 1)) * s) 0) := by
      unfold outer
      dsimp only
      rw [hst]
      dsimp only
      rw [pyRange_nat, inner_loop hg D _ _ y s (y * b) (img_length ..) hr hcol s (Nat.le_refl s), ok_bind, img_succ]
      have e : (h - y) * s - s = (h - (y + 1)) * s := by
        rw [show h - y = (h - (y + 1)) + 1 by omega, Nat.succ_mul]; omega
      rw [e]; rfl
    refine ⟨((y * b + s / k : Nat) : Int), 8 - (w : Int) - (w : Int) * ((s % k : Nat) : Int), ?_, ?_⟩
    · rw [List.range_succ, List.map_append, List.foldlM_append, run, ok_bind]
      simp only [List.map_cons, List.map_nil, foldlM_cons, foldlM_nil, bind_ok_right]
      exact pass
    · have e : (y + 1) * b = y * b + b := Nat.succ_mul y b
      rw [e]
      unfold Good at hg
      rcases hg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        (split <;> omega)

/-! Putting it together -/

def pad (data : List UInt8) (required : Int) : List String × List UInt8 :=
  if NL.len data < required then
        (([] : List String) ++ (["Image data is not rectangular. Adding padding. | source=pypdf.generic._image_xobject"] : (List String)),
          (data ++ (NL.pyRepeat ([(0 : UInt8)] : (List UInt8)) (required - NL.len data))))
      else
        (([] : List String), data)

theorem pad_length (data : List UInt8) (required : Int) : required ≤ ((pad data required).2.length : Int) := by
  unfold pad len
  split
  · simp [pyRepeat]; omega
  · dsimp only; omega

def oldTail (p : List String × List UInt8) (H S bits mask factor : Int) (buf : List UInt8) : Res (List UInt8 × List String) :=
  List.foldlM (m := Res) (outer p.2 S bits mask factor) (0, 8 - bits, buf) (pyRange 0 H) >>= fun st => .ok (st.2.2, p.1)

def newTail {F : Type} [Flt F] (E : Ext F) (p : List String × List UInt8) (H S B bits mask factor : Int) (buf : List UInt8) : Res (List UInt8 × List String) :=
  newSamples E (pySlice p.2 none (some (H * B))) bits mask factor >>= fun samples =>
    pyFloorDiv 8 bits >>= fun k => .ok ((pyRange 0 H).foldl (rowStep samples S (B * k)) buf, p.1)

theorem tails {F : Type} [Flt F] (E : Ext F) {w k f : Nat} (hg : Good w k f) (p : List String × List UInt8) (H S : Int)
    (h0 : 0 ≤ S * H) (hp : H * Int.fdiv (S * w + 7) 8 ≤ (p.2.length : Int)) :
    newTail E p H S (Int.fdiv (S * w + 7) 8) w (((2 ^ w : Nat) : Int) - 1) f (List.replicate (S * H).toNat 0) =
      oldTail p H S w (((2 ^ w : Nat) : Int) - 1) f (List.replicate (S * H).toNat 0) := by
  have hk : pyFloorDiv 8 (w : Int) = .ok (k : Int) := by
    rcases hg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rfl
  unfold newTail oldTail
  rw [samples_ok E _ hg, ok_bind, hk, ok_bind]
  by_cases hH : H ≤ 0
  · have e : pyRange 0 H = [] := by simp [pyRange]; omega
    rw [e]; rfl
  · have hS : 0 ≤ S := by
      refine Int.not_lt.1 fun hS => ?_
      have := Int.mul_neg_of_neg_of_pos hS (Int.not_le.1 hH)
      omega
    obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hS
    obtain ⟨h, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt (Int.not_le.1 hH))
    have hB : Int.fdiv ((s : Int) * (w : Int) + 7) 8 = (((s * w + 7) / 8 : Nat) : Int) := by
      rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]; simp
    rw [hB] at hp ⊢
    generalize hb : (s * w + 7) / 8 = b at hp ⊢
    have e1 : ((h : Int) * (b : Int)) = ((h * b : Nat) : Int) := by simp
    have e2 : ((s : Int) * (h : Int)).toNat = h * s := by rw [← Int.natCast_mul, Int.toNat_natCast, Nat.mul_comm]
    have e3 : ((b : Int) * (k : Int)) = ((b * k : Nat) : Int) := by simp
    have hD : h * b ≤ p.2.length := by rw [e1] at hp; omega
    have e4 : pySlice p.2 none (some ((h * b : Nat) : Int)) = p.2.take (h * b) := by
      simp only [pySlice, bound_nat, Nat.min_eq_left hD, List.drop_zero]
    have hk0 : 0 < k := by unfold Good at hg; omega
    have hs : s ≤ b * k := by
      unfold Good at hg
      rcases hg with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
    obtain ⟨idx, bit, run, -⟩ := outer_loop hg p.2 b s h hb.symm hD h (Nat.le_refl h)
    rw [e1, e2, e3, e4, pyRange_nat, new_rows (G w f) p.2 b s k h hk0 hs hD h (Nat.le_refl h), run]
    rfl

theorem old_eq {F : Type} [Flt F] (E : Ext F) (data : List UInt8) (size : Int × Int) (bits colors : Int) (scale : Bool) :
    Old.bits2byte E data size bits colors scale =
      if E.get_configuration.image_maximum_buffer_size < size.1 * colors * size.2 then .error (.other "LimitReachedError")
      else filled (size.1 * colors * size.2) (0 : UInt8) >>= fun buf => pyShl 1 bits >>= fun m =>
        (if (scale = true) ∧ (¬(m - 1 = (0 : Int))) then pyFloorDiv 255 (m - 1) else .ok 1) >>= fun factor =>
        pyFloorDiv (size.1 * colors * bits + 7) 8 >>= fun B =>
        oldTail (pad data (size.2 * B)) size.2 (size.1 * colors) bits (m - 1) factor buf := by
  unfold Old.bits2byte
  simp only [pure_eq_ok, bind_ok_right]
  rfl

theorem new_eq {F : Type} [Flt F] (E : Ext F) (data : List UInt8) (size : Int × Int) (bits colors : Int) (scale : Bool) :
    New.bits2byte E data size bits colors scale =
      if E.get_configuration.image_maximum_buffer_size < size.1 * colors * size.2 then .error (.other "LimitReachedError")
      else filled (size.1 * colors * size.2) (0 : UInt8) >>= fun buf => pyShl 1 bits >>= fun m =>
        (if (scale = true) ∧ (¬(m - 1 = (0 : Int))) then pyFloorDiv 255 (m - 1) else .ok 1) >>= fun factor =>
        pyFloorDiv (size.1 * colors * bits + 7) 8 >>= fun B =>
        newTail E (pad data (size.2 * B)) size.2 (size.1 * colors) B bits (m - 1) factor buf := by
  unfold New.bits2byte newTail newSamples
  simp only [pure_eq_ok, bind_ok_right, bind_assoc]
  rfl

theorem main : Prog.Statement := by
  intro F _ E data size bits colors scale hbits
  have pre : ∃ w k f : Nat, Good w k f ∧ bits = (w : Int) ∧ pyShl 1 bits = .ok ((2 ^ w : Nat) : Int) ∧
      (if (scale = true) ∧ (¬(((2 ^ w : Nat) : Int) - 1 = (0 : Int))) then pyFloorDiv 255 (((2 ^ w : Nat) : Int) - 1) else .ok 1) = .ok (f : Int) := by
    rcases hbits with rfl | rfl | rfl | rfl <;> cases scale
    · exact ⟨1, 8, 1, by unfold Good; omega, rfl, rfl, rfl⟩
    · exact ⟨1, 8, 255, by unfold Good; omega, rfl, rfl, rfl⟩
    · exact ⟨2, 4, 1, by unfold Good; omega, rfl, rfl, rfl⟩
    · exact ⟨2, 4, 85, by unfold Good; omega, rfl, rfl, rfl⟩
    · exact ⟨4, 2, 1, by unfold Good; omega, rfl, rfl, rfl⟩
    · exact ⟨4, 2, 17, by unfold Good; omega, rfl, rfl, rfl⟩
    · exact ⟨8, 1, 1, by unfold Good; omega, rfl, rfl, rfl⟩
    · exact ⟨8, 1, 1, by unfold Good; omega, rfl, rfl, rfl⟩
  obtain ⟨w, k, f, hg, rfl, hm, hf⟩ := pre
  rw [new_eq, old_eq]
  split
  · rfl
  · by_cases h0 : 0 ≤ size.1 * colors * size.2
    · have hb : pyFloorDiv (size.1 * colors * (w : Int) + 7) 8 = .ok (Int.fdiv (size.1 * colors * (w : Int) + 7) 8) := rfl
      simp only [filled, if_pos h0, ok_bind, hm, hf, hb]
      exact tails E hg _ _ _ h0 (pad_length _ _)
    · simp [filled, h0]
