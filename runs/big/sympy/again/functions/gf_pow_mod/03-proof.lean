theorem slice_all {α : Type} (xs : List α) : pySlice xs none none = xs := by simp [pySlice]

theorem foldlM_map' {α β σ : Type} (g : σ → β → Res σ) (f : α → β) (xs : List α) (s : σ) :
    List.foldlM (m := Res) g s (xs.map f) = List.foldlM (m := Res) (fun s x => g s (f x)) s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, foldlM_cons, foldlM_cons]
    exact bind_congr_right fun a _ => ih a

theorem bind_assoc' {α β γ : Type} (x : Res α) (f : α → Res β) (g : β → Res γ) :
    ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := by cases x <;> rfl

theorem foldlM_app {α σ : Type} (g : σ → α → Res σ) (xs ys : List α) (s : σ) :
    List.foldlM (m := Res) g s (xs ++ ys) = (List.foldlM (m := Res) g s xs >>= fun s => List.foldlM (m := Res) g s ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, foldlM_cons, foldlM_cons, bind_assoc']
    exact bind_congr_right fun a _ => ih a

theorem range_shift (a b d : Int) : pyRange (a + d) (b + d) = (pyRange a b).map (fun j => j + d) := by
  have h : (b + d - (a + d)).toNat = (b - a).toNat := by omega
  unfold pyRange
  rw [h, List.map_map]
  congr 1
  funext k
  show a + d + (k : Int) = a + (k : Int) + d
  omega

theorem range_split (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) : pyRange a c = pyRange a b ++ pyRange b c := by
  have h : (c - a).toNat = (b - a).toNat + (c - b).toNat := by omega
  unfold pyRange
  rw [h, List.range_add, List.map_append, List.map_map]
  congr 2
  funext k
  show a + (((b - a).toNat + k : Nat) : Int) = b + (k : Int)
  omega

theorem mem_range {a b i : Int} (h : i ∈ pyRange a b) : a ≤ i ∧ i < b := by
  simp only [pyRange, List.mem_map, List.mem_range] at h
  obtain ⟨k, hk, rfl⟩ := h
  omega

def innO (h g : List Int) (dg i c lo hi : Int) : Res Int :=
  List.foldlM (m := Res) (fun c j => pyGet h (i + j - dg) >>= fun a => pyGet g (dg - j) >>= fun b => .ok (c - a * b)) c (pyRange lo hi)

def innN (h g : List Int) (i c lo hi : Int) : Res Int :=
  List.foldlM (m := Res) (fun c j => pyGet h j >>= fun a => pyGet g (i - j) >>= fun b => .ok (c - a * b)) c (pyRange lo hi)

theorem inner_eq (h g : List Int) (dg i c lo hi lo' hi' : Int) (e1 : lo' = lo + (i - dg)) (e2 : hi' = hi + (i - dg)) :
    innN h g i c lo' hi' = innO h g dg i c lo hi := by
  unfold innN innO
  rw [e1, e2, range_shift, foldlM_map']
  apply foldlM_congr
  intro c j _
  have h1 : j + (i - dg) = i + j - dg := by omega
  have h2 : i - (i + j - dg) = dg - j := by omega
  simp only [h1, h2]

def bO (g : List Int) (df dg inv p : Int) (h : List Int) (i : Int) : Res (List Int) :=
  pyGet h i >>= fun c => innO h g dg i c (max 0 (dg - i)) (min (df - i) (dg - 1) + 1) >>= fun c =>
    pyMod (if i ≤ df - dg then c * inv else c) p >>= fun v => pyModify h i (fun _ => .ok v)

def bN1 (g : List Int) (dg inv p : Int) (h : List Int) (i : Int) : Res (List Int) :=
  pyGet h i >>= fun c => innN h g i c (if dg < i then i - dg else 0) i >>= fun c =>
    pyMod (c * inv) p >>= fun v => pyModify h i (fun _ => .ok v)

def bN2 (g : List Int) (dq dg p : Int) (h : List Int) (i : Int) : Res (List Int) :=
  pyGet h i >>= fun c => innN h g i c (if dg < i then i - dg else 0) (dq + 1) >>= fun c =>
    pyMod c p >>= fun v => pyModify h i (fun _ => .ok v)

theorem lo_eq (dg i : Int) : (if dg < i then i - dg else 0) = max 0 (dg - i) + (i - dg) := by
  split <;> omega

theorem pass1 (g : List Int) (df dg inv p : Int) (h : List Int) (i : Int) (h2 : i ≤ df - dg) :
    bN1 g dg inv p h i = bO g df dg inv p h i := by
  unfold bN1 bO
  apply bind_congr_right
  intro c _
  rw [inner_eq h g dg i c _ _ _ _ (lo_eq dg i) (show i = min (df - i) (dg - 1) + 1 + (i - dg) by omega)]
  simp only [if_pos h2]

theorem pass2 (g : List Int) (df dg inv p : Int) (h : List Int) (i : Int) (h2 : df - dg + 1 ≤ i) :
    bN2 g (df - dg) dg p h i = bO g df dg inv p h i := by
  have h3 : ¬ i ≤ df - dg := by omega
  unfold bN2 bO
  apply bind_congr_right
  intro c _
  rw [inner_eq h g dg i c _ _ _ _ (lo_eq dg i) (show df - dg + 1 = min (df - i) (dg - 1) + 1 + (i - dg) by omega)]
  simp only [if_neg h3]

theorem loops (f g : List Int) (df dg inv p : Int) (h0 : 0 ≤ dg) (h : dg ≤ df) :
    List.foldlM (m := Res) (bO g df dg inv p) f (pyRange 0 (df + 1)) =
      (List.foldlM (m := Res) (bN1 g dg inv p) f (pyRange 0 (df - dg + 1)) >>= fun h =>
        List.foldlM (m := Res) (bN2 g (df - dg) dg p) h (pyRange (df - dg + 1) (df + 1))) := by
  rw [range_split 0 (df - dg + 1) (df + 1) (by omega) (by omega), foldlM_app]
  rw [foldlM_congr (f := bN1 g dg inv p) (g := bO g df dg inv p) _ f (fun s x hx =>
    pass1 g df dg inv p s x (by have := mem_range hx; omega))]
  apply bind_congr_right
  intro a _
  exact (foldlM_congr _ _ (fun s x hx => pass2 g df dg inv p s x (mem_range hx).1)).symm


theorem fl2 (a : Int) : pyFloorDiv a 2 = .ok (a / 2) := by
  simp [pyFloorDiv, Int.fdiv_eq_ediv_of_nonneg]
theorem fm2 (a : Int) : Int.fmod a 2 = a % 2 := Int.fmod_eq_emod_of_nonneg a (by omega)
theorem md2 (a : Int) : pyMod a 2 = .ok (a % 2) := by
  simp [pyMod, fm2]
theorem sq2 (e : Int) : e ^ (Int.toNat 2) = e * e := by
  rw [show Int.toNat 2 = 2 from rfl, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

theorem bind_left {α β : Type} {A B : Res α} (k : α → Res β) (h : A = B) : (A >>= k) = (B >>= k) := by rw [h]

theorem sqr_eq {F : Type} [Flt F] (E : Ext F) (f : List Int) (p : Int) (K : Unit) :
    New._gf_sqr_dense E f p K = Old.gf_sqr E f p K := by
  unfold New._gf_sqr_dense Old.gf_sqr Shared.gf_degree
  simp only [pure_eq_ok, bind_ok_right]
  apply bind_left
  apply foldlM_congr
  intro h i hi
  have hb := mem_range hi
  generalize len f - 1 = D at hb ⊢
  have e1 : (if D < i then i - D else 0) = max 0 (i - D) := by split <;> omega
  have e2 : (i + 1) / 2 = max 0 (i - D) + (min i D - max 0 (i - D) + 1) / 2 - 1 + 1 := by omega
  simp only [fl2, md2, fm2, ok_bind, e1, e2]
  apply bind_congr_right
  intro c _
  by_cases hp : i % 2 = 0
  · have hp' := eq_true hp
    have h1 : ((min i D - max 0 (i - D) + 1) % 2 = 0) = False := eq_false (by omega)
    have h2 : max 0 (i - D) + (min i D - max 0 (i - D) + 1) / 2 - 1 + 1 = i / 2 := by omega
    simp only [hp', h1, h2, sq2, not_false_eq_true, if_true]
  · have hp' := eq_false hp
    have h1 : ((min i D - max 0 (i - D) + 1) % 2 = 0) = True := eq_true (by omega)
    simp only [hp', h1, not_true_eq_false, if_false]

def R {F : Type} [Flt F] (E : Ext F) (f g : List Int) (inv p : Int) : Res (List Int) :=
  List.foldlM (m := Res) (bN1 g (len g - 1) inv p) f (pyRange 0 (len f - 1 - (len g - 1) + 1)) >>= fun h =>
    List.foldlM (m := Res) (bN2 g (len f - 1 - (len g - 1)) (len g - 1) p) h (pyRange (len f - 1 - (len g - 1) + 1) (len f - 1 + 1)) >>= fun h =>
      Shared.gf_strip E (pySlice h (some (len f - 1 - (len g - 1) + 1)) none)

theorem rem_old {F : Type} [Flt F] (E : Ext F) (f g : List Int) (p : Int) (K : Unit) (hg : ¬ len g = 0)
    (hd : ¬ len f - 1 < len g - 1) :
    Shared.gf_rem E f g p K = ((pyGet g 0 >>= fun u => E.ring_invert u p) >>= fun inv => R E f g inv p) := by
  have pg := len_nonneg g
  have hg' := eq_false hg
  have hd' := eq_false hd
  unfold Shared.gf_rem Shared.gf_div Shared.gf_degree
  simp only [pure_eq_ok, hg', hd', not_false_eq_true, not_true_eq_false, if_false, bind_assoc', ok_bind, bind_ok_right]
  apply bind_congr_right
  intro u _
  apply bind_congr_right
  intro inv _
  unfold R
  change (List.foldlM (m := Res) (bO g (len f - 1) (len g - 1) inv p) f (pyRange 0 (len f - 1 + 1)) >>= _) = _
  rw [loops f g (len f - 1) (len g - 1) inv p (by omega) (by omega), bind_assoc']

theorem rem_new {F : Type} [Flt F] (E : Ext F) (f g : List Int) (inv : Int) (known : Bool) (p : Int) (K : Unit)
    (hg : ¬ len g = 0) (hd : ¬ len f - 1 < len g - 1) :
    New._gf_rem_inv E f g inv known p K =
      ((if ¬ (known = true) then (pyGet g 0 >>= fun u => E.ring_invert u p) else .ok inv) >>= fun inv =>
        R E f g inv p >>= fun r => .ok (r, inv, true)) := by
  have hg' := eq_false hg
  have hd' := eq_false hd
  unfold New._gf_rem_inv R
  simp only [pure_eq_ok, hg', hd', not_false_eq_true, not_true_eq_false, if_false, bind_assoc', ok_bind, bind_ok_right, slice_all]
  rfl

def Inv {F : Type} [Flt F] (E : Ext F) (g : List Int) (p inv : Int) (known : Bool) : Prop :=
  known = true → (pyGet g 0 >>= fun u => E.ring_invert u p) = .ok inv

theorem rem_step {F : Type} [Flt F] (E : Ext F) (f g : List Int) (inv : Int) (known : Bool) (p : Int) (K : Unit)
    (hi : Inv E g p inv known) :
    (∃ r inv' known', New._gf_rem_inv E f g inv known p K = .ok (r, inv', known') ∧ Shared.gf_rem E f g p K = .ok r ∧
      Inv E g p inv' known') ∨
    (∃ e, New._gf_rem_inv E f g inv known p K = .error e ∧ Shared.gf_rem E f g p K = .error e) := by
  by_cases hg : len g = 0
  · refine .inr ⟨.zeroDiv, ?_, ?_⟩
    · simp [New._gf_rem_inv, hg]
    · simp [Shared.gf_rem, Shared.gf_div, hg]
  by_cases hd : len f - 1 < len g - 1
  · have hg' := eq_false hg
    have hd' := eq_true hd
    refine .inl ⟨f, inv, known, ?_, ?_, hi⟩
    · unfold New._gf_rem_inv
      simp only [pure_eq_ok, hg', hd', not_false_eq_true, not_true_eq_false, if_false, if_true]
    · unfold Shared.gf_rem Shared.gf_div Shared.gf_degree
      simp only [pure_eq_ok, hg', hd', not_false_eq_true, not_true_eq_false, if_false, if_true, ok_bind]
  rw [rem_old E f g p K hg hd, rem_new E f g inv known p K hg hd]
  unfold Inv at hi ⊢
  generalize (pyGet g 0 >>= fun u => E.ring_invert u p) = Q at hi ⊢
  have hq : (if ¬ (known = true) then Q else .ok inv) = Q := by
    cases known with
    | false => simp
    | true => rw [hi rfl]; simp
  rw [hq]
  clear hq
  cases Q with
  | error err => exact .inr ⟨err, rfl, rfl⟩
  | ok inv' =>
    simp only [ok_bind]
    cases R E f g inv' p with
    | error e => exact .inr ⟨e, rfl, rfl⟩
    | ok r => exact .inl ⟨r, inv', true, rfl, rfl, fun _ => rfl⟩

theorem while_fin {σ τ β : Type} {f : σ → Res (Step σ Empty)} {g : τ → Res (Step τ Empty)} (R : σ → τ → Prop) (s : σ) (t : τ)
    (kf : σ ⊕ Empty → Res β) (kg : τ ⊕ Empty → Res β) (h0 : R s t)
    (step : ∀ s t, R s t → Match R R Eq (f s) (g t)) (hk : ∀ s t, R s t → kf (.inl s) = kg (.inl t)) :
    (whileStep f s >>= kf) = (whileStep g t >>= kg) := by
  rcases whileStep_rel R R s t h0 step with ⟨s', t', hs, ht, hq⟩ | ⟨r, _, _⟩ | ⟨e, hs, ht⟩
  · rw [hs, ht]; exact hk s' t' hq
  · exact nomatch r
  · rw [hs, ht]; rfl

abbrev SN := List Int × Int × Bool × Int × List Int
abbrev SO := List Int × Int × List Int

def tailN {F : Type} [Flt F] (E : Ext F) (g : List Int) (p : Int) (K : Unit) (h : List Int) (inv : Int) (known : Bool) (m : Int)
    (f : List Int) : Res (Step SN Empty) :=
  if ¬ ¬ (Int.fdiv m (2 ^ (Int.toNat 1)) = 0) then .ok (.stop (h, inv, known, Int.fdiv m (2 ^ (Int.toNat 1)), f))
  else Old.gf_sqr E f p K >>= fun f => New._gf_rem_inv E f g inv known p K >>= fun t =>
    .ok (.next (h, t.2.1, t.2.2, Int.fdiv m (2 ^ (Int.toNat 1)), t.1))

def tailO {F : Type} [Flt F] (E : Ext F) (g : List Int) (p : Int) (K : Unit) (h : List Int) (m : Int)
    (f : List Int) : Res (Step SO Empty) :=
  if ¬ ¬ (Int.fdiv m (2 ^ (Int.toNat 1)) = 0) then .ok (.stop (h, Int.fdiv m (2 ^ (Int.toNat 1)), f))
  else Old.gf_sqr E f p K >>= fun f => Shared.gf_rem E f g p K >>= fun f =>
    .ok (.next (h, Int.fdiv m (2 ^ (Int.toNat 1)), f))

def Rel {F : Type} [Flt F] (E : Ext F) (g : List Int) (p : Int) (s : SN) (t : SO) : Prop :=
  t = (s.1, s.2.2.2.1, s.2.2.2.2) ∧ Inv E g p s.2.1 s.2.2.1

theorem tails {F : Type} [Flt F] (E : Ext F) (g : List Int) (p : Int) (K : Unit) (h : List Int) (inv : Int) (known : Bool) (m : Int)
    (f : List Int) (hi : Inv E g p inv known) :
    Match (Rel E g p) (Rel E g p) Eq (tailN E g p K h inv known m f) (tailO E g p K h m f) := by
  unfold tailN tailO
  generalize Int.fdiv m (2 ^ (Int.toNat 1)) = n
  by_cases hn : n = 0
  · have hn' := eq_true hn
    simp only [hn', not_true_eq_false, not_false_eq_true, if_true]
    exact Match.stop ⟨rfl, hi⟩
  · have hn' := eq_false hn
    simp only [hn', not_true_eq_false, not_false_eq_true, if_false]
    cases Old.gf_sqr E f p K with
    | error e => exact Match.error
    | ok f1 =>
      simp only [ok_bind]
      rcases rem_step E f1 g inv known p K hi with ⟨r, inv', known', h1, h2, h3⟩ | ⟨e, h1, h2⟩
      · rw [h1, h2]
        exact Match.next ⟨rfl, h3⟩
      · rw [h1, h2]
        exact Match.error

theorem main : Prog.Statement := by
  intro F _ E f n g p K
  unfold New.gf_pow_mod Old.gf_pow_mod
  simp only [pure_eq_ok, bind_ok_right, sqr_eq]
  by_cases h0 : n = 0
  · have h0' := eq_true h0
    simp only [h0', not_true_eq_false, not_false_eq_true, if_true]
  have h0' := eq_false h0
  by_cases h1 : n = 1
  · have h1' := eq_true h1
    simp only [h0', h1', not_true_eq_false, not_false_eq_true, if_true, if_false]
  have h1' := eq_false h1
  by_cases h2 : n = 2
  · have h2' := eq_true h2
    simp only [h0', h1', h2', not_true_eq_false, not_false_eq_true, if_true, if_false]
  have h2' := eq_false h2
  simp only [h0', h1', h2', not_true_eq_false, not_false_eq_true, if_false]
  refine while_fin (Rel E g p) _ _ _ _ ⟨rfl, fun h => nomatch h⟩ ?_ ?_
  · intro s t hst
    obtain ⟨h, inv, known, n, f⟩ := s
    obtain ⟨ht, hi⟩ := hst
    subst ht
    change Inv E g p inv known at hi
    change Match (Rel E g p) (Rel E g p) Eq
      ((if ¬ (Int.fmod n 2 = 0) then
          (Shared.gf_mul E h f p K >>= fun h => New._gf_rem_inv E h g inv known p K >>= fun t => .ok (t.1, t.2.1, t.2.2, n - 1))
        else .ok (h, inv, known, n)) >>= fun (s : List Int × Int × Bool × Int) => tailN E g p K s.1 s.2.1 s.2.2.1 s.2.2.2 f)
      ((if ¬ (Int.fmod n 2 = 0) then
          (Shared.gf_mul E h f p K >>= fun h => Shared.gf_rem E h g p K >>= fun h => .ok (h, n - 1))
        else .ok (h, n)) >>= fun (s : List Int × Int) => tailO E g p K s.1 s.2 f)
    by_cases hn : Int.fmod n 2 = 0
    · have hn' := eq_true hn
      simp only [hn', not_true_eq_false, if_false, ok_bind]
      exact tails E g p K h inv known n f hi
    · have hn' := eq_false hn
      simp only [hn', not_false_eq_true, if_true]
      cases Shared.gf_mul E h f p K with
      | error e => exact Match.error
      | ok h1 =>
        simp only [ok_bind]
        rcases rem_step E h1 g inv known p K hi with ⟨r, inv', known', h1, h2, h3⟩ | ⟨e, h1, h2⟩
        · rw [h1, h2]
          exact tails E g p K r inv' known' (n - 1) f h3
        · rw [h1, h2]
          exact Match.error
  · intro s t hst
    obtain ⟨ht, _⟩ := hst
    subst ht
    rfl
