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
    List.foldlM (m := Res) (fun w i => pyGet w i >>= fun u => f u >>= fun v => pyModify w i (fun _ => .ok v)) (pre ++ rest)
      ((List.range' pre.length rest.length).map (fun k : Nat => (k : Int))) =
    (List.mapM (m := Res) f rest >>= fun ys => .ok (pre ++ ys)) := by
  induction rest with
  | nil => intro pre; rfl
  | cons x rest ih =>
    intro pre
    have hg : (pre ++ x :: rest)[pre.length]? = some x := by simp
    rw [List.length_cons, List.range'_succ, List.map_cons, foldlM_cons, mapM_cons', pyGet_nat hg, ok_bind]
    cases f x with
    | error e => rfl
    | ok y =>
      have hs : (pre ++ x :: rest).set pre.length y = (pre ++ [y]) ++ rest := by simp
      have ih' := ih (pre ++ [y])
      rw [List.length_append] at ih'
      simp only [ok_bind, pyModify_nat hg, hs]
      refine ih'.trans ?_
      cases List.mapM (m := Res) f rest with
      | error e => rfl
      | ok ys => simp

theorem wrap_ok {F : Type} [Flt F] (E : Prog.Ext F) (d n : Int) (h1 : -n ≤ d) (h2 : d < n) :
    Prog.Shared.maybe_wrap_dim E d n true = .ok (if d < 0 then d + n else d) := by
  have a : ¬ n ≤ 0 := by omega
  have b : ¬ (d < -n ∨ n - 1 < d) := by omega
  simp only [Prog.Shared.maybe_wrap_dim, if_neg a, if_neg b, pure_eq_ok]

theorem wrap_err {F : Type} [Flt F] (E : Prog.Ext F) (d n : Int) (hn : 0 < n) (h : ¬(-n ≤ d ∧ d < n)) :
    Prog.Shared.maybe_wrap_dim E d n true = .error (.other "AssertionError") := by
  have a : ¬ n ≤ 0 := by omega
  have b : d < -n ∨ n - 1 < d := by omega
  simp only [Prog.Shared.maybe_wrap_dim, if_neg a, if_pos b, error_bind]

theorem check_loop (g : Unit → Int → Res Unit) (f : Int → Res Int) (h : ∀ u d, g u d = (f d >>= fun _ => .ok ())) (ds : List Int) :
    List.foldlM (m := Res) g () ds = (List.mapM (m := Res) f ds >>= fun _ => .ok ()) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [foldlM_cons, mapM_cons', h]
    cases f d with
    | error e => rfl
    | ok w =>
      rw [ok_bind, ok_bind, ok_bind, ih]
      cases List.mapM (m := Res) f ds <;> rfl

theorem or_shuffle {A B C D : Prop} : ((A ∨ B) ∨ (C ∨ D)) ↔ ((A ∨ C) ∨ (B ∨ D)) := by
  constructor <;> rintro ((h | h) | (h | h)) <;> simp [h]

theorem wrap_mem {F : Type} [Flt F] (E : Prog.Ext F) (n : Int) (dims : List Int) : ∀ ws,
    List.mapM (m := Res) (fun u => Prog.Shared.maybe_wrap_dim E u n true) dims = .ok ws →
      ∀ i, 0 ≤ i → i < n → (i ∈ ws ↔ (i ∈ dims ∨ i - n ∈ dims)) := by
  induction dims with
  | nil => intro ws h; rw [mapM_nil'] at h; cases h; simp
  | cons d ds ih =>
    intro ws h i h0 h1
    rw [mapM_cons'] at h
    by_cases hr : -n ≤ d ∧ d < n
    · rw [wrap_ok E d n hr.1 hr.2, ok_bind] at h
      cases hm : List.mapM (m := Res) (fun u => Prog.Shared.maybe_wrap_dim E u n true) ds with
      | error e => rw [hm, error_bind] at h; cases h
      | ok ys =>
        rw [hm, ok_bind] at h
        cases h
        have hw : i = (if d < 0 then d + n else d) ↔ (i = d ∨ i - n = d) := by split <;> omega
        rw [List.mem_cons, List.mem_cons, List.mem_cons, ih ys hm i h0 h1, hw]
        exact or_shuffle
    · rw [wrap_err E d n (by omega) hr, error_bind] at h; cases h

theorem enum_mem_aux {α : Type} (xs : List α) : ∀ (k : Nat), ∀ p ∈ (xs.zipIdx k).map (fun p => ((p.2 : Int), p.1)),
    (k : Int) ≤ p.1 ∧ p.1 < k + len xs := by
  induction xs with
  | nil => intro k p hp; simp at hp
  | cons x xs ih =>
    intro k p hp
    have hl := len_nonneg xs
    rw [List.zipIdx_cons, List.map_cons, List.mem_cons] at hp
    rw [len_cons]
    rcases hp with rfl | hp
    · constructor
      · exact Int.le_refl _
      · show (k : Int) < k + (len xs + 1)
        omega
    · have h := ih (k + 1) p hp
      omega

theorem enum_mem {α : Type} (xs : List α) (p : Int × α) (hp : p ∈ pyEnum xs) : 0 ≤ p.1 ∧ p.1 < len xs := by
  have h := enum_mem_aux xs 0 p hp
  omega

theorem ite_iff {A B : Prop} [Decidable A] [Decidable B] {α : Type} (h : A ↔ B) (x y : α) :
    (if A then x else y) = (if B then x else y) := by
  by_cases a : A
  · rw [if_pos a, if_pos (h.mp a)]
  · rw [if_neg a, if_neg (fun b => a (h.mpr b))]

theorem main : Prog.Statement := by
  intro F _ E li dims
  simp only [New.squeeze_dims, Old.squeeze_dims, Old._copy, pure_eq_ok, bind_ok_right, copy_nil]
  by_cases hd : len dims = 0
  · simp only [if_pos hd]
  · simp only [if_neg hd]
    have m : List.foldlM (m := Res) (fun w i => pyGet w i >>= fun u => Prog.Shared.maybe_wrap_dim E u (len li) true >>= fun v => pyModify w i (fun _ => .ok v))
        dims (pyRange 0 (len dims)) = List.mapM (m := Res) (fun u => Prog.Shared.maybe_wrap_dim E u (len li) true) dims := by
      rw [pyRange_len (len dims) dims.length rfl]
      refine (modify_loop (fun u => Prog.Shared.maybe_wrap_dim E u (len li) true) dims []).trans ?_
      cases List.mapM (m := Res) (fun u => Prog.Shared.maybe_wrap_dim E u (len li) true) dims <;> rfl
    rw [m, check_loop _ (fun u => Prog.Shared.maybe_wrap_dim E u (len li) true) ?hstep]
    case hstep =>
      intro u d
      by_cases hr : d < -(len li) ∨ len li ≤ d
      · simp only [if_pos hr]
        first | done | (cases Prog.Shared.maybe_wrap_dim E d (len li) true <;> rfl)
      · simp only [if_neg hr]
        rw [wrap_ok E d (len li) (by omega) (by omega)]
        first | done | rfl
    simp only [bind_assoc, ok_bind]
    cases hm : List.mapM (m := Res) (fun u => Prog.Shared.maybe_wrap_dim E u (len li) true) dims with
    | error e => rfl
    | ok ws =>
      simp only [ok_bind]
      refine Eq.trans ?_ (foldlM_idx li _ (fun s p => if ¬ p.2 = 1 ∨ ¬ p.1 ∈ ws then s ++ [p.2] else s) _ ?_).symm
      · refine congrArg Except.ok (foldl_congr _ _ ?_)
        intro s p hp
        have hb := enum_mem li p hp
        have hi := wrap_mem E (len li) dims ws hm p.1 hb.1 hb.2
        exact ite_iff (by rw [hi, not_or]) _ _
      · intro s i x _ _ hx
        by_cases h1 : x = 1 <;> by_cases h2 : i ∈ ws <;> simp [hx, h1, h2]
