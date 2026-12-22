theorem pyPos_nat {n k : Nat} (h : k < n) : pyPos n (k : Int) = some k := by
  have a : (0 : Int) ≤ (k : Int) := by omega
  have b : (k : Int) < (n : Int) := by omega
  unfold pyPos
  simp only [if_pos a, if_pos b, Int.toNat_natCast]

theorem lt_of_get {α : Type} {xs : List α} {k : Nat} {x : α} (h : xs[k]? = some x) : k < xs.length := by
  rcases Nat.lt_or_ge k xs.length with h1 | h1
  · exact h1
  · rw [List.getElem?_eq_none h1] at h; cases h

theorem pyGet_nat {α : Type} {xs : List α} {k : Nat} {x : α} (h : xs[k]? = some x) : pyGet xs (k : Int) = .ok x := by
  unfold pyGet
  rw [pyPos_nat (lt_of_get h)]
  simp only [h]

theorem pyGet_in {α : Type} (xs : List α) (i : Int) (h0 : 0 ≤ i) (h1 : i < len xs) : ∃ x, pyGet xs i = .ok x := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hk : k < xs.length := by unfold len at h1; omega
  exact ⟨xs[k], pyGet_nat (List.getElem?_eq_getElem hk)⟩

theorem pyPos_neg (n : Nat) (d : Int) (h0 : -(n : Int) ≤ d) (h1 : d < 0) : pyPos n (d + n) = pyPos n d := by
  have a : 0 ≤ d + (n : Int) := by omega
  have b : d + (n : Int) < n := by omega
  have c : ¬ 0 ≤ d := by omega
  unfold pyPos
  simp only [if_pos a, if_pos b, if_neg c, if_pos h0]

theorem pyGet_neg {α : Type} (xs : List α) (d : Int) (h0 : -(len xs) ≤ d) (h1 : d < 0) : pyGet xs (d + len xs) = pyGet xs d := by
  unfold pyGet len
  rw [pyPos_neg _ d h0 h1]

theorem pyModify_neg {α : Type} (xs : List α) (d : Int) (f : α → Res α) (h0 : -(len xs) ≤ d) (h1 : d < 0) :
    pyModify xs (d + len xs) f = pyModify xs d f := by
  unfold pyModify len
  rw [pyPos_neg _ d h0 h1]

theorem pyRange_len (n : Int) (m : Nat) (h : n = m) : pyRange 0 n = (List.range' 0 m).map (fun k : Nat => (k : Int)) := by
  subst h
  have e : ((m : Int) - 0).toNat = m := by omega
  unfold pyRange
  rw [e, List.range_eq_range']
  simp only [Int.zero_add]

theorem idx_aux {α σ : Type} (xs : List α) (f : σ → Int → Res σ) (g : σ → Int × α → σ)
    (h : ∀ s i x, 0 ≤ i → i < len xs → pyGet xs i = .ok x → f s i = .ok (g s (i, x))) (rest : List α) :
    ∀ (pre : List α) (s : σ), xs = pre ++ rest →
      List.foldlM (m := Res) f s ((List.range' pre.length rest.length).map (fun k : Nat => (k : Int))) =
        .ok (List.foldl g s ((rest.zipIdx pre.length).map (fun p => ((p.2 : Int), p.1)))) := by
  induction rest with
  | nil => intro pre s _; rfl
  | cons x rest ih =>
    intro pre s hx
    have hg : xs[pre.length]? = some x := by rw [hx]; simp
    have hl := lt_of_get hg
    have e := h s (pre.length : Int) x (by omega) (by unfold len; omega) (pyGet_nat hg)
    have ih' := ih (pre ++ [x]) (g s ((pre.length : Int), x)) (by rw [hx]; simp)
    rw [List.length_append] at ih'
    rw [List.length_cons, List.range'_succ, List.map_cons, foldlM_cons, e, ok_bind, List.zipIdx_cons, List.map_cons, List.foldl_cons]
    exact ih'

/-- A loop over positions that reads the item is a loop over `enumerate`. -/
theorem foldlM_idx {α σ : Type} (xs : List α) (f : σ → Int → Res σ) (g : σ → Int × α → σ) (s : σ)
    (h : ∀ s i x, 0 ≤ i → i < len xs → pyGet xs i = .ok x → f s i = .ok (g s (i, x))) :
    List.foldlM (m := Res) f s (pyRange 0 (len xs)) = .ok (List.foldl g s (pyEnum xs)) := by
  rw [pyRange_len (len xs) xs.length rfl]
  exact idx_aux xs f g h xs [] s rfl

theorem enum_snd_aux {α : Type} (xs : List α) : ∀ k : Nat, ((xs.zipIdx k).map (fun p => ((p.2 : Int), p.1))).map Prod.snd = xs := by
  induction xs with
  | nil => intro k; rfl
  | cons x xs ih => intro k; rw [List.zipIdx_cons, List.map_cons, List.map_cons, ih]

theorem foldl_enum_snd {α σ : Type} (g : σ → α → σ) (xs : List α) (s : σ) :
    List.foldl (fun s (p : Int × α) => g s p.2) s (pyEnum xs) = List.foldl g s xs := by
  have e : (pyEnum xs).map Prod.snd = xs := enum_snd_aux xs 0
  calc List.foldl (fun s (p : Int × α) => g s p.2) s (pyEnum xs)
      = List.foldl g s ((pyEnum xs).map Prod.snd) := (List.foldl_map).symm
    _ = List.foldl g s xs := by rw [e]

theorem copy_acc {α : Type} (xs : List α) : ∀ acc : List α, List.foldl (fun out x => out ++ [x]) acc xs = acc ++ xs := by
  induction xs with
  | nil => intro acc; simp
  | cons x xs ih => intro acc; rw [List.foldl_cons, ih]; simp

theorem copy_nil {α : Type} (xs : List α) : List.foldl (fun out x => out ++ [x]) [] xs = xs := by
  rw [copy_acc]; rfl

theorem map_same {α : Type} (xs : List α) : List.map (fun x => x) xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, ih]

theorem ite_ok {α : Type} (c : Prop) [Decidable c] (a b : α) :
    (if c then (Except.ok a : Res α) else Except.ok b) = Except.ok (if c then a else b) := by
  split <;> rfl

theorem pyModify_nat {α : Type} {xs : List α} {k : Nat} {x : α} (h : xs[k]? = some x) (f : α → Res α) :
    pyModify xs (k : Int) f = (f x >>= fun y => .ok (xs.set k y)) := by
  unfold pyModify
  rw [pyPos_nat (lt_of_get h)]
  simp only [h, pure_eq_ok]

/-- A loop that replaces every item in place is `mapM`. -/
theorem modify_loop {α : Type} (f : α → Res α) (rest : List α) : ∀ pre : List α,
    List.foldlM (m := Res) (fun w i => pyModify w i (fun _ => pyGet w i >>= f)) (pre ++ rest)
      ((List.range' pre.length rest.length).map (fun k : Nat => (k : Int))) =
    (List.mapM (m := Res) f rest >>= fun ys => .ok (pre ++ ys)) := by
  induction rest with
  | nil => intro pre; rfl
  | cons x rest ih =>
    intro pre
    have hg : (pre ++ x :: rest)[pre.length]? = some x := by simp
    rw [List.length_cons, List.range'_succ, List.map_cons, foldlM_cons, mapM_cons', pyModify_nat hg, pyGet_nat hg, ok_bind]
    cases f x with
    | error e => rfl
    | ok y =>
      have hs : (pre ++ x :: rest).set pre.length y = (pre ++ [y]) ++ rest := by simp
      have ih' := ih (pre ++ [y])
      rw [List.length_append] at ih'
      rw [ok_bind, ok_bind, ok_bind, hs]
      refine ih'.trans ?_
      cases List.mapM (m := Res) f rest with
      | error e => rfl
      | ok ys => simp

theorem bind_unit_right (x : Res Unit) : (x >>= fun _ => Except.ok ()) = x := by cases x <;> rfl

theorem get_cases (xs : List Int) (i : Int) : (∃ x, pyGet xs i = .ok x) ∨ pyGet xs i = .error .index := by
  unfold pyGet
  cases pyPos xs.length i with
  | none => exact .inr rfl
  | some k =>
    cases h : xs[k]? with
    | none => exact .inr (by simp only [h])
    | some x => exact .inl ⟨x, by simp only [h]⟩

theorem mem_pyRange (a b x : Int) : x ∈ pyRange a b ↔ a ≤ x ∧ x < b := by
  unfold pyRange
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨(x - a).toNat, by rw [List.mem_range]; omega, by omega⟩

theorem pyRange_shift (k : Int) : pyRange 2 k = (pyRange 0 (k - 2)).map (fun i => i + 2) := by
  unfold pyRange
  rw [List.map_map, Int.sub_zero]
  apply List.map_congr_left
  intro n _
  show (2 : Int) + (n : Int) = 0 + (n : Int) + 2
  omega

theorem foldlM_map' {σ : Type} (f : σ → Int → Res σ) (h : Int → Int) (l : List Int) : ∀ s,
    List.foldlM (m := Res) f s (l.map h) = List.foldlM (m := Res) (fun s x => f s (h x)) s l := by
  induction l with
  | nil => intro s; rfl
  | cons x l ih =>
    intro s
    rw [List.map_cons, foldlM_cons, foldlM_cons]
    exact bind_congr_right fun a _ => ih a

theorem loop_next {f : Unit → Int → Res (Step Unit Unit)} {l : List Int} {g : Unit ⊕ Unit → Res Unit}
    (h : ∀ x ∈ l, f () x = .ok (.next ())) : (loopStep f () l >>= g) = g (.inl ()) := by
  have e : loopStep f () l = .ok (.inl ()) := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      unfold loopStep
      rw [h x (by simp)]
      exact ih fun y hy => h y (by simp [hy])
  rw [e, ok_bind]

theorem loop_err {σ : Type} {f : σ → Int → Res σ} (e : Err) (P : Int → Prop) (l : List Int)
    (h : ∀ x ∈ l, (∀ s, f s x = .error e) ∨ (P x ∧ ∀ s, ∃ s', f s x = .ok s')) (hn : ¬ ∀ x ∈ l, P x) :
    ∀ s, List.foldlM (m := Res) f s l = .error e := by
  induction l with
  | nil => exact absurd (by intro x hx; cases hx) hn
  | cons x l ih =>
    intro s
    rw [foldlM_cons]
    rcases h x (by simp) with h1 | ⟨hp, h1⟩
    · rw [h1 s, error_bind]
    · obtain ⟨s', hs⟩ := h1 s
      rw [hs, ok_bind]
      refine ih (fun y hy => h y (by simp [hy])) ?_ s'
      intro hall
      apply hn
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hp
      · exact hall y hy

theorem finish {γ : Type} (Good : Prop) (pre c : Res Unit) (F G : Unit → Res γ) (h : pre = c ∨ (pre = .ok () ∧ Good))
    (h1 : c = .ok () → F () = G ()) (h2 : ∀ e, c = .error e → Good → F () = .error e) : (pre >>= F) = (c >>= G) := by
  rcases h with h | ⟨h, good⟩
  · rw [h]
    cases c with
    | error e => rfl
    | ok u => cases u; exact h1 rfl
  · rw [h, ok_bind]
    cases c with
    | error e => exact h2 e rfl good
    | ok u => cases u; exact h1 rfl

theorem ne_bind {α β : Type} {x : Res α} {f : α → Res β} {b : β} (h : ∀ a, f a ≠ .ok b) : (x >>= f) ≠ .ok b := by
  cases x with
  | error e => intro h'; cases h'
  | ok a => exact h a

theorem ne_ite {α : Type} {c : Prop} [Decidable c] {a b z : α} (h1 : a ≠ z) (h2 : b ≠ z) : (if c then a else b) ≠ z := by
  split
  · exact h1
  · exact h2

theorem ne_err {α : Type} {e : Err} {b : α} : (Except.error e : Res α) ≠ .ok b := by intro h; cases h

theorem ex_bind {α β : Type} {x : Res α} {f : α → Res β} (h : ∀ a, ∃ e, f a = .error e) : ∃ e, (x >>= f) = .error e := by
  cases x with
  | error e => exact ⟨e, rfl⟩
  | ok a => exact h a

theorem loop_ne {f : Unit → Int → Res (Step Unit Unit)} {k : Int} {g : Unit ⊕ Unit → Res Unit} (hk : 2 < k)
    (h : ∃ e, f () 2 = .error e) : (loopStep f () (pyRange 2 k) >>= g) ≠ .ok () := by
  obtain ⟨e, h⟩ := h
  have r : pyRange 2 k = 2 :: (pyRange 2 k).tail := by
    have q : (k - 2).toNat = (k - 2).toNat - 1 + 1 := by omega
    unfold pyRange
    rw [q, List.range_succ_eq_map, List.map_cons]
    rfl
  rw [r]
  unfold loopStep
  rw [h]
  intro h'
  cases h'

theorem non_neg_ok {F : Type} [Flt F] (E : Prog.Ext F) (xs : List Int)
    (h : ∀ t, 0 ≤ t → t < len xs → ∃ v, pyGet xs t = .ok v ∧ 0 ≤ v) : Prog.Shared.check_non_negative E xs = false := by
  have h' : ∀ x ∈ xs, 0 ≤ x := by
    intro x hx
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
    have hl := lt_of_get hk
    obtain ⟨v, hv, h0⟩ := h (k : Int) (by omega) (by unfold len; omega)
    rw [pyGet_nat hk] at hv
    cases hv
    exact h0
  have e : ∀ ys : List Int, (∀ x ∈ ys, 0 ≤ x) → List.foldl (fun (b : Bool) (v : Int) => if v < 0 then true else b) false ys = false := by
    intro ys
    induction ys with
    | nil => intro _; rfl
    | cons y ys ih =>
      intro hy
      have h0 := hy y (by simp)
      rw [List.foldl_cons, if_neg (by omega)]
      exact ih fun x hx => hy x (by simp [hx])
  exact e xs h'

theorem arith (a p d w : Int) : a + 2 * p - (d * (w - 1) + 1) = a + 2 * p - d * (w - 1) - 1 := by omega

theorem for1_eq {F : Type} [Flt F] (E : Prog.Ext F) (i w b s p d : List Int) (g : Int) :
    Prog.New.check_shape_forward_for1 E i w b s p d g = Prog.Shared.check_shape_forward_for0 E i w (some b) s p d g := rfl

def Good (i w : List Int) (b : Option (List Int)) (s p d : List Int) (g : Int) : Prop :=
  len w = len i ∧ len s = len i - 2 ∧ len p = len i - 2 ∧ len d = len i - 2 ∧ ∃ w0 w1, pyGet w 0 = .ok w0 ∧ ¬ w0 < g ∧ pyMod w0 g = .ok 0 ∧
    pyGet w 1 = .ok w1 ∧ pyGet i 1 = .ok (w1 * g) ∧ ∀ x, b = some x → len x = 1 ∧ pyGet x 0 = .ok w0

def PassGood (i w s p d : List Int) (t : Int) : Prop :=
  ∃ step pad a di we, pyGet s t = .ok step ∧ pyGet p t = .ok pad ∧ pyGet i (t + 2) = .ok a ∧ pyGet d t = .ok di ∧ pyGet w (t + 2) = .ok we ∧
    ¬ (a + 2 * pad - di * (we - 1) - 1 < 0 ∨ step ≤ 0 ∨ pad < 0)

theorem c0_ok {F : Type} [Flt F] (E : Prog.Ext F) (i w : List Int) (b : Option (List Int)) (s p d : List Int) (g : Int)
    (hg : Good i w b s p d g) (hp : ∀ t, 0 ≤ t → t < len i - 2 → PassGood i w s p d t) :
    Prog.Shared.check_shape_forward_for0 E i w b s p d g = .ok () := by
  obtain ⟨l1, l2, l3, l4, w0, w1, hw0, n0, hm, hw1, hi1, hb⟩ := hg
  have np : Prog.Shared.check_non_negative E p = false := non_neg_ok E p (by
    intro t h0 h1
    obtain ⟨step, pad, a, di, we, _, e2, _, _, _, ok⟩ := hp t h0 (by omega)
    exact ⟨pad, e2, by omega⟩)
  have ns : Prog.Shared.check_non_negative E s = false := non_neg_ok E s (by
    intro t h0 h1
    obtain ⟨step, pad, a, di, we, e1, _, _, _, _, ok⟩ := hp t h0 (by omega)
    exact ⟨step, e1, by omega⟩)
  cases b with
  | none =>
    simp only [Prog.Shared.check_shape_forward_for0, np, ns, Bool.false_eq_true, reduceIte, if_neg (not_not_intro l1), hw0, ok_bind, if_neg n0, hm,
      hw1, hi1, not_true_eq_false, pure_eq_ok, error_bind]
    refine Eq.trans (loop_next ?_) ?_
    · intro x hx
      have hr := (mem_pyRange _ _ _).mp hx
      obtain ⟨t, rfl⟩ : ∃ t, x = t + 2 := ⟨x - 2, by omega⟩
      obtain ⟨step, pad, a, di, we, _, e2, e3, e4, e5, ok⟩ := hp t (by omega) (by omega)
      have nn : ¬ (a + 2 * pad < di * (we - 1) + 1) := by omega
      simp only [Int.add_sub_cancel, e2, e3, e4, e5, ok_bind, if_neg nn]
    · rfl
  | some x =>
    obtain ⟨hx1, hx0⟩ := hb x rfl
    simp only [Prog.Shared.check_shape_forward_for0, np, ns, Bool.false_eq_true, reduceIte, if_neg (not_not_intro l1), hw0, ok_bind, if_neg n0, hm,
      hw1, hi1, hx0, if_pos hx1, decide_true, not_true_eq_false, pure_eq_ok, error_bind]
    refine Eq.trans (loop_next ?_) ?_
    · intro x hx
      have hr := (mem_pyRange _ _ _).mp hx
      obtain ⟨t, rfl⟩ : ∃ t, x = t + 2 := ⟨x - 2, by omega⟩
      obtain ⟨step, pad, a, di, we, _, e2, e3, e4, e5, ok⟩ := hp t (by omega) (by omega)
      have nn : ¬ (a + 2 * pad < di * (we - 1) + 1) := by omega
      simp only [Int.add_sub_cancel, e2, e3, e4, e5, ok_bind, if_neg nn]
    · rfl

theorem c0_dil {F : Type} [Flt F] (E : Prog.Ext F) (i w : List Int) (b : Option (List Int)) (s p d : List Int) (g : Int)
    (hk : 2 < len i) (h : Prog.Shared.check_shape_forward_for0 E i w b s p d g = .ok ()) : 0 < len d := by
  rcases d with _ | ⟨x, d⟩
  · exfalso
    revert h
    change Prog.Shared.check_shape_forward_for0 E i w b s p [] g ≠ .ok ()
    cases b with
    | none =>
      simp only [Prog.Shared.check_shape_forward_for0, pure_eq_ok, bind_ok_right, error_bind]
      repeat' first
        | exact ne_err
        | refine loop_ne hk ?_
        | refine ne_ite ?_ ?_
        | refine ne_bind fun _ => ?_
        | (refine ex_bind fun _ => ex_bind fun _ => ?_; simp only [pyGet_nil, error_bind]; exact ⟨_, rfl⟩)
    | some x =>
      simp only [Prog.Shared.check_shape_forward_for0, pure_eq_ok, bind_ok_right, error_bind]
      repeat' first
        | exact ne_err
        | refine loop_ne hk ?_
        | refine ne_ite ?_ ?_
        | refine ne_bind fun _ => ?_
        | (refine ex_bind fun _ => ex_bind fun _ => ?_; simp only [pyGet_nil, error_bind]; exact ⟨_, rfl⟩)
  · have := len_nonneg d
    rw [len_cons]
    omega

theorem main : Prog.Statement := by
  intro F _ E i w b s p d g
  cases b with
  | none =>
    simp only [New.conv_output_size, Old.conv_output_size, for1_eq, pure_eq_ok, bind_ok_right, bind_unit_right]
    refine finish (Good i w none s p d g) _ _ _ _ ?_ ?_ ?_
    · by_cases b1 : len w = len i
      case neg => exact Or.inl (by simp only [if_pos b1])
      simp only [if_neg (not_not_intro b1)]
      by_cases b2 : len s = len i - 2
      case neg => exact Or.inl (by simp only [if_pos b2])
      simp only [if_neg (not_not_intro b2)]
      by_cases b3 : len p = len i - 2
      case neg => exact Or.inl (by simp only [if_pos b3])
      simp only [if_neg (not_not_intro b3)]
      by_cases b4 : len d = len i - 2
      case neg => exact Or.inl (by simp only [if_pos b4])
      simp only [if_neg (not_not_intro b4)]
      by_cases b5 : g = 0
      · exact Or.inl (by simp only [if_pos b5])
      simp only [if_neg b5]
      have hk : 2 ≤ len i := by have := len_nonneg s; omega
      obtain ⟨w0, hw0⟩ := pyGet_in w 0 (by omega) (by omega)
      obtain ⟨w1, hw1⟩ := pyGet_in w 1 (by omega) (by omega)
      obtain ⟨i1, hi1⟩ := pyGet_in i 1 (by omega) (by omega)
      have hm : pyMod w0 g = .ok (Int.fmod w0 g) := by simp only [pyMod, if_neg b5]
      simp only [hw0, ok_bind]
      by_cases b6 : w0 < g
      · exact Or.inl (by simp only [if_pos b6])
      simp only [if_neg b6, hm, ok_bind]
      by_cases b7 : Int.fmod w0 g = 0
      case neg => exact Or.inl (by simp only [if_pos b7])
      simp only [if_neg (not_not_intro b7), hw1, hi1, ok_bind]
      by_cases b8 : i1 = w1 * g
      case neg => exact Or.inl (by simp only [if_pos b8])
      simp only [if_neg (not_not_intro b8)]
      exact Or.inr ⟨by first | rfl | simp only [ok_bind], b1, b2, b3, b4, w0, w1, hw0, b6, by rw [hm, b7], hw1, by rw [hi1, b8], fun x hx => by cases hx⟩
    · intro hc
      simp only [hc, ite_self, ok_bind, List.nil_append, List.cons_append, pyRange_shift, foldlM_map']
      refine bind_congr_right fun a0 _ => bind_congr_right fun a1 _ => ?_
      refine foldlM_congr _ _ ?_
      intro st x hx
      have hr := (mem_pyRange _ _ _).mp hx
      have hd := c0_dil E i w none s p d g (by omega) hc
      rcases get_cases s x with ⟨x1, h1⟩ | h1 <;> rcases get_cases p x with ⟨x2, h2⟩ | h2 <;>
        rcases get_cases i (x + 2) with ⟨x3, h3⟩ | h3 <;> rcases get_cases d x with ⟨x4, h4⟩ | h4 <;>
        rcases get_cases w (x + 2) with ⟨x5, h5⟩ | h5 <;>
        simp only [h1, h2, h3, h4, h5, Int.add_sub_cancel, decide_eq_true hd, reduceIte, ok_bind, error_bind, arith]
    · intro e hc good
      have good' := good
      obtain ⟨l1, l2, l3, l4, w0, w1, hw0, _⟩ := good'
      have hk : 2 ≤ len i := by have := len_nonneg s; omega
      obtain ⟨i0, hi0⟩ := pyGet_in i 0 (by omega) (by omega)
      simp only [hc, hw0, hi0, ok_bind]
      refine loop_err e (PassGood i w s p d) _ ?_ ?_ _
      · intro x hx
        have hr := (mem_pyRange _ _ _).mp hx
        obtain ⟨x1, h1⟩ := pyGet_in s x (by omega) (by omega)
        obtain ⟨x2, h2⟩ := pyGet_in p x (by omega) (by omega)
        obtain ⟨x3, h3⟩ := pyGet_in i (x + 2) (by omega) (by omega)
        obtain ⟨x4, h4⟩ := pyGet_in d x (by omega) (by omega)
        obtain ⟨x5, h5⟩ := pyGet_in w (x + 2) (by omega) (by omega)
        by_cases bad : x3 + 2 * x2 - x4 * (x5 - 1) - 1 < 0 ∨ x1 ≤ 0 ∨ x2 < 0
        · left
          intro st
          simp only [h1, h2, h3, h4, h5, ok_bind, if_pos bad, error_bind]
        · right
          refine ⟨⟨x1, x2, x3, x4, x5, h1, h2, h3, h4, h5, bad⟩, ?_⟩
          intro st
          have hz : ¬ x1 = 0 := by omega
          simp only [h1, h2, h3, h4, h5, ok_bind, if_neg bad, pyFloorDiv, if_neg hz]
          exact ⟨_, rfl⟩
      · intro hall
        have h := c0_ok E i w none s p d g good fun t h0 h1 => hall t ((mem_pyRange _ _ _).mpr ⟨h0, h1⟩)
        rw [hc] at h
        cases h
  | some bl =>
    simp only [New.conv_output_size, Old.conv_output_size, for1_eq, pure_eq_ok, bind_ok_right, bind_unit_right]
    refine finish (Good i w (some bl) s p d g) _ _ _ _ ?_ ?_ ?_
    · by_cases b1 : len w = len i
      case neg => exact Or.inl (by simp only [if_pos b1])
      simp only [if_neg (not_not_intro b1)]
      by_cases b2 : len s = len i - 2
      case neg => exact Or.inl (by simp only [if_pos b2])
      simp only [if_neg (not_not_intro b2)]
      by_cases b3 : len p = len i - 2
      case neg => exact Or.inl (by simp only [if_pos b3])
      simp only [if_neg (not_not_intro b3)]
      by_cases b4 : len d = len i - 2
      case neg => exact Or.inl (by simp only [if_pos b4])
      simp only [if_neg (not_not_intro b4)]
      by_cases b5 : g = 0
      · exact Or.inl (by simp only [if_pos b5])
      simp only [if_neg b5]
      have hk : 2 ≤ len i := by have := len_nonneg s; omega
      obtain ⟨w0, hw0⟩ := pyGet_in w 0 (by omega) (by omega)
      obtain ⟨w1, hw1⟩ := pyGet_in w 1 (by omega) (by omega)
      obtain ⟨i1, hi1⟩ := pyGet_in i 1 (by omega) (by omega)
      have hm : pyMod w0 g = .ok (Int.fmod w0 g) := by simp only [pyMod, if_neg b5]
      simp only [hw0, ok_bind]
      by_cases b6 : w0 < g
      · exact Or.inl (by simp only [if_pos b6])
      simp only [if_neg b6, hm, ok_bind]
      by_cases b7 : Int.fmod w0 g = 0
      case neg => exact Or.inl (by simp only [if_pos b7])
      simp only [if_neg (not_not_intro b7), hw1, hi1, ok_bind]
      by_cases b8 : i1 = w1 * g
      case neg => exact Or.inl (by simp only [if_pos b8])
      simp only [if_neg (not_not_intro b8)]
      by_cases b9 : len bl = 1
      · obtain ⟨x0, hx0⟩ := pyGet_in bl 0 (by omega) (by omega)
        simp only [if_pos b9, hx0, ok_bind]
        by_cases b10 : x0 = w0
        · exact Or.inr ⟨by simp only [decide_eq_true b10, not_true_eq_false, reduceIte, ok_bind], b1, b2, b3, b4, w0, w1, hw0, b6, by rw [hm, b7],
            hw1, by rw [hi1, b8], fun y hy => by cases hy; exact ⟨b9, by rw [hx0, b10]⟩⟩
        · exact Or.inl (by simp only [decide_eq_false b10, Bool.false_eq_true, not_false_eq_true, reduceIte])
      · exact Or.inl (by simp only [if_neg b9, ok_bind, Bool.false_eq_true, not_false_eq_true, reduceIte])
    · intro hc
      simp only [hc, ite_self, ok_bind, List.nil_append, List.cons_append, pyRange_shift, foldlM_map']
      refine bind_congr_right fun a0 _ => bind_congr_right fun a1 _ => ?_
      refine foldlM_congr _ _ ?_
      intro st x hx
      have hr := (mem_pyRange _ _ _).mp hx
      have hd := c0_dil E i w (some bl) s p d g (by omega) hc
      rcases get_cases s x with ⟨x1, h1⟩ | h1 <;> rcases get_cases p x with ⟨x2, h2⟩ | h2 <;>
        rcases get_cases i (x + 2) with ⟨x3, h3⟩ | h3 <;> rcases get_cases d x with ⟨x4, h4⟩ | h4 <;>
        rcases get_cases w (x + 2) with ⟨x5, h5⟩ | h5 <;>
        simp only [h1, h2, h3, h4, h5, Int.add_sub_cancel, decide_eq_true hd, reduceIte, ok_bind, error_bind, arith]
    · intro e hc good
      have good' := good
      obtain ⟨l1, l2, l3, l4, w0, w1, hw0, _⟩ := good'
      have hk : 2 ≤ len i := by have := len_nonneg s; omega
      obtain ⟨i0, hi0⟩ := pyGet_in i 0 (by omega) (by omega)
      simp only [hc, hw0, hi0, ok_bind]
      refine loop_err e (PassGood i w s p d) _ ?_ ?_ _
      · intro x hx
        have hr := (mem_pyRange _ _ _).mp hx
        obtain ⟨x1, h1⟩ := pyGet_in s x (by omega) (by omega)
        obtain ⟨x2, h2⟩ := pyGet_in p x (by omega) (by omega)
        obtain ⟨x3, h3⟩ := pyGet_in i (x + 2) (by omega) (by omega)
        obtain ⟨x4, h4⟩ := pyGet_in d x (by omega) (by omega)
        obtain ⟨x5, h5⟩ := pyGet_in w (x + 2) (by omega) (by omega)
        by_cases bad : x3 + 2 * x2 - x4 * (x5 - 1) - 1 < 0 ∨ x1 ≤ 0 ∨ x2 < 0
        · left
          intro st
          simp only [h1, h2, h3, h4, h5, ok_bind, if_pos bad, error_bind]
        · right
          refine ⟨⟨x1, x2, x3, x4, x5, h1, h2, h3, h4, h5, bad⟩, ?_⟩
          intro st
          have hz : ¬ x1 = 0 := by omega
          simp only [h1, h2, h3, h4, h5, ok_bind, if_neg bad, pyFloorDiv, if_neg hz]
          exact ⟨_, rfl⟩
      · intro hall
        have h := c0_ok E i w (some bl) s p d g good fun t h0 h1 => hall t ((mem_pyRange _ _ _).mpr ⟨h0, h1⟩)
        rw [hc] at h
        cases h
