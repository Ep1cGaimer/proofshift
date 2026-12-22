def NotOk {β : Type} (x : Res β) : Prop := ∀ u, x ≠ .ok u

def EN (x : Res (Step Unit Unit)) : Prop := (∃ e, x = .error e) ∨ x = .ok (.next ())

theorem no_err {β : Type} {e : Err} : NotOk (.error e : Res β) := by
  intro u h
  cases h

theorem no_ite {β : Type} {c : Prop} [Decidable c] {x y : Res β} (hx : NotOk x) (hy : NotOk y) :
    NotOk (if c then x else y) := by
  split
  · exact hx
  · exact hy

theorem no_bind {α β : Type} {x : Res α} {f : α → Res β} (h : ∀ a, NotOk (f a)) : NotOk (x >>= f) := by
  cases x with
  | error e => exact no_err
  | ok a => exact h a

theorem no_bind_left {α β : Type} {x : Res α} {f : α → Res β} (h : NotOk x) : NotOk (x >>= f) := by
  cases x with
  | error e => exact no_err
  | ok a => exact absurd rfl (h a)

theorem en_err {e : Err} : EN (.error e) := .inl ⟨e, rfl⟩

theorem en_next : EN (.ok (.next ())) := .inr rfl

theorem en_ite {c : Prop} [Decidable c] {x y : Res (Step Unit Unit)} (hx : EN x) (hy : EN y) : EN (if c then x else y) := by
  split
  · exact hx
  · exact hy

theorem en_bind {α : Type} {x : Res α} {f : α → Res (Step Unit Unit)} (h : ∀ a, EN (f a)) : EN (x >>= f) := by
  cases x with
  | error e => exact en_err
  | ok a => exact h a

theorem loop_no {f : Unit → Int → Res (Step Unit Unit)} {xs : List Int} {i : Int} (hn : ∀ x, EN (f () x)) (hi : i ∈ xs)
    (hb : NotOk (f () i)) : NotOk (loopStep f () xs) := by
  induction xs with
  | nil => cases hi
  | cons x xs ih =>
    rcases hn x with ⟨e, he⟩ | he
    · simp only [loopStep, he]
      exact no_err
    · simp only [loopStep, he]
      rcases List.mem_cons.mp hi with h | h
      · subst h
        exact absurd he (hb _)
      · exact ih h

theorem check_no {F : Type} [Flt F] (E : Ext F) (input weight : List Int) (bias : Option (List Int)) (stride padding dilation : List Int)
    (groups i : Int) (hi : i ∈ pyRange 2 (len input)) (hbad : NotOk (pyGet padding (i - 2)) ∨ NotOk (pyGet dilation (i - 2))) :
    NotOk (Shared.check_shape_forward_for0 E input weight bias stride padding dilation groups) := by
  unfold Shared.check_shape_forward_for0
  cases bias <;> rcases hbad with hp | hp
  all_goals
    simp only [pure_eq_ok, error_bind]
    repeat' first
      | exact no_err
      | exact no_bind_left hp
      | refine no_bind_left (loop_no ?_ hi ?_)
      | refine no_ite ?_ ?_
      | refine no_bind fun _ => ?_
  all_goals
    intro x
    repeat' first
      | exact en_err
      | exact en_next
      | refine en_ite ?_ ?_
      | refine en_bind fun _ => ?_

theorem check_need {F : Type} [Flt F] (E : Ext F) (input weight : List Int) (bias : Option (List Int)) (stride padding dilation : List Int)
    (groups i : Int) (hi : i ∈ pyRange 2 (len input)) (u : Unit)
    (h : Shared.check_shape_forward_for0 E input weight bias stride padding dilation groups = .ok u) :
    (∃ a, pyGet padding (i - 2) = .ok a) ∧ (∃ a, pyGet dilation (i - 2) = .ok a) := by
  constructor
  · cases hp : pyGet padding (i - 2) with
    | error e => exact absurd h (check_no E input weight bias stride padding dilation groups i hi (.inl (by rw [hp]; exact no_err)) u)
    | ok a => exact ⟨a, rfl⟩
  · cases hp : pyGet dilation (i - 2) with
    | error e => exact absurd h (check_no E input weight bias stride padding dilation groups i hi (.inr (by rw [hp]; exact no_err)) u)
    | ok a => exact ⟨a, rfl⟩

theorem for1_eq {F : Type} [Flt F] (E : Ext F) (input weight b stride padding dilation : List Int) (groups : Int) :
    New.check_shape_forward_for1 E input weight b stride padding dilation groups =
      Shared.check_shape_forward_for0 E input weight (some b) stride padding dilation groups := rfl

theorem bind_unit (x : Res Unit) : (x >>= fun _ => (.ok () : Res Unit)) = x := by cases x <;> rfl

theorem res_assoc {α β γ : Type} (x : Res α) (f : α → Res β) (g : β → Res γ) : ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := by
  cases x <;> rfl

theorem split_conv {α β : Type} {G C : Res α} {T1 T2 : α → Res β} (hG : G = C) (hT : ∀ u, C = .ok u → T1 u = T2 u) :
    (G >>= T1) = (C >>= T2) := by
  subst hG
  exact bind_congr_right hT

theorem ite_same {c : Prop} [Decidable c] {x y C : Res Unit} (h1 : x = C) (h2 : ¬ c → y = C) : (if c then x else y) = C := by
  by_cases h : c
  · rw [if_pos h]; exact h1
  · rw [if_neg h]; exact h2 h

theorem get_pos (xs : List Int) (i a : Int) (h : pyGet xs i = .ok a) : 0 < len xs := by
  cases xs with
  | nil => rw [pyGet_nil] at h; cases h
  | cons x xs =>
    have := len_nonneg xs
    simp only [len_cons]
    omega

theorem sub_succ (a b : Int) : a - (b + 1) = a - b - 1 := by omega

theorem len1 (xs : List Int) (h : len xs = 1) : ∃ a, xs = [a] := by
  rcases xs with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> first
    | exact ⟨_, rfl⟩
    | (exfalso; simp [len] at h; done)
    | (exfalso; simp [len] at h; omega)

theorem len3 (xs : List Int) (h : len xs = 3) : ∃ a b c, xs = [a, b, c] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> first
    | exact ⟨_, _, _, rfl⟩
    | (exfalso; simp [len] at h; done)
    | (exfalso; simp [len] at h; omega)

theorem nonneg1 {F : Type} [Flt F] (E : Ext F) (a : Int) (h : ¬ a < 0) : Shared.check_non_negative E [a] = false := by
  simp only [Shared.check_non_negative, List.foldl_cons, List.foldl_nil, if_neg h]

theorem len5 (xs : List Int) (h : len xs = 5) : ∃ a b c d e, xs = [a, b, c, d, e] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, t⟩⟩⟩⟩⟩⟩ <;> first
    | exact ⟨_, _, _, _, _, rfl⟩
    | (exfalso; simp [len] at h; done)
    | (exfalso; simp [len] at h; omega)

theorem nonneg3 {F : Type} [Flt F] (E : Ext F) (a b c : Int) (h : ¬ a < 0) (h' : ¬ b < 0) (h'' : ¬ c < 0) :
    Shared.check_non_negative E [a, b, c] = false := by
  simp only [Shared.check_non_negative, List.foldl_cons, List.foldl_nil, if_neg h, if_neg h', if_neg h'']

theorem check_ok {F : Type} [Flt F] (E : Ext F) (i0 i1 i2 i3 i4 w0 w1 w2 w3 w4 s0 s1 s2 p0 p1 p2 d0 d1 d2 groups : Int)
    (bias : Option (List Int)) (hbias : bias = none ∨ bias = some [w0])
    (h4 : ¬ groups = 0) (h5 : ¬ w0 < groups) (h6 : Int.fmod w0 groups = 0) (h7 : i1 = w1 * groups)
    (hp0 : ¬ p0 < 0) (hp1 : ¬ p1 < 0) (hp2 : ¬ p2 < 0) (hs0 : ¬ s0 ≤ 0) (hs1 : ¬ s1 ≤ 0) (hs2 : ¬ s2 ≤ 0)
    (a0 : ¬ i2 + 2 * p0 ≤ d0 * (w2 - 1)) (a1 : ¬ i3 + 2 * p1 ≤ d1 * (w3 - 1)) (a2 : ¬ i4 + 2 * p2 ≤ d2 * (w4 - 1)) :
    Shared.check_shape_forward_for0 E [i0, i1, i2, i3, i4] [w0, w1, w2, w3, w4] bias [s0, s1, s2] [p0, p1, p2] [d0, d1, d2] groups
      = .ok () := by
  have n0 : ¬ i2 + 2 * p0 < d0 * (w2 - 1) + 1 := fun h => a0 (Int.lt_add_one_iff.mp h)
  have n1 : ¬ i3 + 2 * p1 < d1 * (w3 - 1) + 1 := fun h => a1 (Int.lt_add_one_iff.mp h)
  have n2 : ¬ i4 + 2 * p2 < d2 * (w4 - 1) + 1 := fun h => a2 (Int.lt_add_one_iff.mp h)
  have hm : pyMod w0 groups = .ok 0 := by rw [← h6]; simp [pyMod, h4]
  have cp := nonneg3 E p0 p1 p2 hp0 hp1 hp2
  have cs := nonneg3 E s0 s1 s2 (by omega) (by omega) (by omega)
  have hr : pyRange 2 5 = [2, 3, 4] := rfl
  have li : len [i0, i1, i2, i3, i4] = 5 := rfl
  have lw : len [w0, w1, w2, w3, w4] = 5 := rfl
  have lb : len [w0] = 1 := rfl
  have gi1 : pyGet [i0, i1, i2, i3, i4] 1 = .ok i1 := rfl
  have gi2 : pyGet [i0, i1, i2, i3, i4] 2 = .ok i2 := rfl
  have gi3 : pyGet [i0, i1, i2, i3, i4] 3 = .ok i3 := rfl
  have gi4 : pyGet [i0, i1, i2, i3, i4] 4 = .ok i4 := rfl
  have gw0 : pyGet [w0, w1, w2, w3, w4] 0 = .ok w0 := rfl
  have gw1 : pyGet [w0, w1, w2, w3, w4] 1 = .ok w1 := rfl
  have gw2 : pyGet [w0, w1, w2, w3, w4] 2 = .ok w2 := rfl
  have gw3 : pyGet [w0, w1, w2, w3, w4] 3 = .ok w3 := rfl
  have gw4 : pyGet [w0, w1, w2, w3, w4] 4 = .ok w4 := rfl
  have gb : pyGet [w0] 0 = .ok w0 := rfl
  have gp0 : pyGet [p0, p1, p2] 0 = .ok p0 := rfl
  have gp1 : pyGet [p0, p1, p2] 1 = .ok p1 := rfl
  have gp2 : pyGet [p0, p1, p2] 2 = .ok p2 := rfl
  have gd0 : pyGet [d0, d1, d2] 0 = .ok d0 := rfl
  have gd1 : pyGet [d0, d1, d2] 1 = .ok d1 := rfl
  have gd2 : pyGet [d0, d1, d2] 2 = .ok d2 := rfl
  have e0 : (2 : Int) - 2 = 0 := rfl
  have e1 : (3 : Int) - 2 = 1 := rfl
  have e2 : (4 : Int) - 2 = 2 := rfl
  rcases hbias with rfl | rfl <;>
    simp only [Shared.check_shape_forward_for0, cp, cs, li, lw, lb, gi1, gi2, gi3, gi4, gw0, gw1, gw2, gw3, gw4, gb,
      gp0, gp1, gp2, gd0, gd1, gd2, hm, hr, e0, e1, e2,
      h5, ← h7, n0, n1, n2, loopStep, ok_bind, error_bind, pure_eq_ok, not_true_eq_false, if_false, if_true, Bool.false_eq_true, decide_true]

/-- The three size tests in a row. -/
theorem three {A B D : Prop} [Decidable A] [Decidable B] [Decidable D] {C : Res Unit}
    (h : ¬ A → ¬ B → ¬ D → C = .ok ()) :
    ((if A then .ok true else if B then .ok true else .ok (decide D) : Res Bool) >>= fun u => if u = true then C else .ok ()) = C := by
  by_cases a : A
  · simp [a]
  · by_cases b : B
    · simp [a, b]
    · by_cases d : D
      · simp [a, b, d]
      · simp [a, b, d, h a b d]

theorem main : Prog.Statement := by
  intro F _ E input weight bias stride padding dilation groups
  unfold New.conv3d Old.conv3d Old.conv_output_size
  by_cases hw : len weight = 5
  · by_cases hi : len input = 5
    · obtain ⟨i0, i1, i2, i3, i4, rfl⟩ := len5 _ hi
      obtain ⟨w0, w1, w2, w3, w4, rfl⟩ := len5 _ hw
      have hr : pyRange 2 5 = [2, 3, 4] := rfl
      have gi0 : pyGet [i0, i1, i2, i3, i4] 0 = .ok i0 := rfl
      have gi1 : pyGet [i0, i1, i2, i3, i4] 1 = .ok i1 := rfl
      have gi2 : pyGet [i0, i1, i2, i3, i4] 2 = .ok i2 := rfl
      have gi3 : pyGet [i0, i1, i2, i3, i4] 3 = .ok i3 := rfl
      have gi4 : pyGet [i0, i1, i2, i3, i4] 4 = .ok i4 := rfl
      have gw0 : pyGet [w0, w1, w2, w3, w4] 0 = .ok w0 := rfl
      have gw1 : pyGet [w0, w1, w2, w3, w4] 1 = .ok w1 := rfl
      have gw2 : pyGet [w0, w1, w2, w3, w4] 2 = .ok w2 := rfl
      have gw3 : pyGet [w0, w1, w2, w3, w4] 3 = .ok w3 := rfl
      have gw4 : pyGet [w0, w1, w2, w3, w4] 4 = .ok w4 := rfl
      simp only [hw, hi, hr, for1_eq, gi0, gi1, gi2, gi3, gi4, gw0, gw1, gw2, gw3, gw4, not_true_eq_false, if_false, pure_eq_ok,
        error_bind, ok_bind, bind_ok_right, bind_unit]
      refine split_conv ?_ ?_
      · refine ite_same rfl fun h1 => ?_
        have h1 := Classical.not_not.mp h1
        obtain ⟨s0, s1, s2, rfl⟩ := len3 _ h1
        refine ite_same rfl fun h2 => ?_
        have h2 := Classical.not_not.mp h2
        obtain ⟨p0, p1, p2, rfl⟩ := len3 _ h2
        refine ite_same rfl fun h3 => ?_
        have h3 := Classical.not_not.mp h3
        obtain ⟨d0, d1, d2, rfl⟩ := len3 _ h3
        refine ite_same rfl fun h4 => ?_
        have hm : pyMod w0 groups = .ok (Int.fmod w0 groups) := by simp [pyMod, h4]
        have gs0 : pyGet [s0, s1, s2] 0 = .ok s0 := rfl
        have gs1 : pyGet [s0, s1, s2] 1 = .ok s1 := rfl
        have gs2 : pyGet [s0, s1, s2] 2 = .ok s2 := rfl
        have gp0 : pyGet [p0, p1, p2] 0 = .ok p0 := rfl
        have gp1 : pyGet [p0, p1, p2] 1 = .ok p1 := rfl
        have gp2 : pyGet [p0, p1, p2] 2 = .ok p2 := rfl
        have gd0 : pyGet [d0, d1, d2] 0 = .ok d0 := rfl
        have gd1 : pyGet [d0, d1, d2] 1 = .ok d1 := rfl
        have gd2 : pyGet [d0, d1, d2] 2 = .ok d2 := rfl
        simp only [hm, gs0, gs1, gs2, gp0, gp1, gp2, gd0, gd1, gd2, ok_bind]
        refine ite_same rfl fun h5 => ?_
        refine ite_same rfl fun h6 => ?_
        refine ite_same rfl fun h7 => ?_
        refine ite_same rfl fun hp0 => ?_
        refine ite_same rfl fun hp1 => ?_
        refine ite_same rfl fun hp2 => ?_
        refine ite_same rfl fun hs0 => ?_
        refine ite_same rfl fun hs1 => ?_
        refine ite_same rfl fun hs2 => ?_
        have h6 := Classical.not_not.mp h6
        have h7 := Classical.not_not.mp h7
        cases bias with
        | none =>
          refine three fun a0 a1 a2 => ?_
          exact check_ok E i0 i1 i2 i3 i4 w0 w1 w2 w3 w4 s0 s1 s2 p0 p1 p2 d0 d1 d2 groups _ (.inl rfl) h4 h5 h6 h7
            hp0 hp1 hp2 hs0 hs1 hs2 a0 a1 a2
        | some b =>
          by_cases hb : len b = 1
          · obtain ⟨b0, rfl⟩ := len1 _ hb
            have gb : pyGet [b0] 0 = .ok b0 := rfl
            simp only [hb, gb, if_true, ok_bind]
            refine ite_same rfl fun h11 => ?_
            have h11 : b0 = w0 := by simpa using h11
            subst h11
            refine three fun a0 a1 a2 => ?_
            exact check_ok E i0 i1 i2 i3 i4 b0 w1 w2 w3 w4 s0 s1 s2 p0 p1 p2 d0 d1 d2 groups _ (.inr rfl) h4 h5 h6 h7
              hp0 hp1 hp2 hs0 hs1 hs2 a0 a1 a2
          · simp only [hb, if_false, ok_bind, Bool.false_eq_true, not_false_eq_true, if_true]
      · intro u hu
        have hmem : ∀ i, i ∈ [2, 3, 4] → i ∈ pyRange 2 (len [i0, i1, i2, i3, i4]) := fun i h => h
        obtain ⟨⟨p0, hp0⟩, ⟨d0, hd0⟩⟩ := check_need E _ _ _ _ _ _ _ 2 (hmem 2 (by simp)) u hu
        obtain ⟨⟨p1, hp1⟩, ⟨d1, hd1⟩⟩ := check_need E _ _ _ _ _ _ _ 3 (hmem 3 (by simp)) u hu
        obtain ⟨⟨p2, hp2⟩, ⟨d2, hd2⟩⟩ := check_need E _ _ _ _ _ _ _ 4 (hmem 4 (by simp)) u hu
        have hp0 : pyGet padding 0 = .ok p0 := hp0
        have hd0 : pyGet dilation 0 = .ok d0 := hd0
        have hp1 : pyGet padding 1 = .ok p1 := hp1
        have hd1 : pyGet dilation 1 = .ok d1 := hd1
        have hp2 : pyGet padding 2 = .ok p2 := hp2
        have hd2 : pyGet dilation 2 = .ok d2 := hd2
        have hd := get_pos _ _ _ hd0
        have e0 : (2 : Int) - 2 = 0 := rfl
        have e1 : (3 : Int) - 2 = 1 := rfl
        have e2 : (4 : Int) - 2 = 2 := rfl
        simp only [hp0, hd0, hp1, hd1, hp2, hd2, hd, e0, e1, e2, gi2, gi3, gi4, gw2, gw3, gw4, decide_true, if_true, ok_bind,
          foldlM_cons, foldlM_nil, res_assoc, sub_succ, List.nil_append, List.cons_append]
    · simp only [hw, hi, not_true_eq_false, not_false_eq_true, if_false, if_true, error_bind]
  · simp only [hw, not_false_eq_true, if_true, error_bind]
