
theorem get_cases {α : Type} (xs : List α) (i : Int) : pyGet xs i = .error .index ∨ ∃ x, pyGet xs i = .ok x := by
  unfold pyGet
  split
  · split
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

theorem pass (inp pad dil wt str : List Int) (d i : Int) (k : Int → Res (List Int)) :
    (pyGet inp d >>= fun a => pyGet pad i >>= fun p => pyGet dil i >>= fun l => pyGet wt d >>= fun w => pyGet str i >>= fun s =>
      pyFloorDiv (((a + (2 : Int) * p) - (l * (w - (1 : Int)))) - (1 : Int)) s >>= k)
    = (pyGet dil i >>= fun l => pyGet wt d >>= fun w => pyGet inp d >>= fun a => pyGet pad i >>= fun p => pyGet str i >>= fun s =>
      pyFloorDiv ((a + (2 : Int) * p) - ((l * (w - (1 : Int))) + (1 : Int))) s >>= k) := by
  rcases get_cases inp d with h1 | ⟨a, h1⟩ <;> rcases get_cases pad i with h2 | ⟨p, h2⟩ <;>
    rcases get_cases dil i with h3 | ⟨l, h3⟩ <;> rcases get_cases wt d with h4 | ⟨w, h4⟩ <;>
    rcases get_cases str i with h5 | ⟨s, h5⟩ <;> simp only [h1, h2, h3, h4, h5, ok_bind, error_bind]
  have e : (a + 2 * p) - (l * (w - 1)) - 1 = (a + 2 * p) - (l * (w - 1) + 1) := by omega
  rw [e]

theorem get_ok {α : Type} (xs : List α) (i : Int) (h0 : 0 ≤ i) (h : i < len xs) : ∃ x, pyGet xs i = .ok x := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have h' : k < xs.length := by simp only [len] at h; omega
  exact ⟨xs[k], by simp [pyGet, pyPos, h']⟩

theorem bind_left {α β : Type} {x y : Res α} (f : α → Res β) (h : x = y) : (x >>= f) = (y >>= f) := by rw [h]

def Nested {F : Type} [NL.Flt F] (E : Ext F) (input : (List Int)) (weight : (List Int)) (bias : (Option (List Int))) (stride : (List Int)) (padding : (List Int)) (dilation : (List Int)) (groups : Int) : NL.Res Unit :=
      (if ¬((NL.len stride) = (2 : Int)) then do
          let u'3 ← Shared.check_shape_forward_for0 E input weight bias stride padding dilation groups
          let did'3 : Unit := u'3
          pure ()
        else do
          let st'60 ← (if ¬((NL.len padding) = (2 : Int)) then do
              let u'4 ← Shared.check_shape_forward_for0 E input weight bias stride padding dilation groups
              let did'4 : Unit := u'4
              pure ()
            else do
              let st'59 ← (if ¬((NL.len dilation) = (2 : Int)) then do
                  let u'5 ← Shared.check_shape_forward_for0 E input weight bias stride padding dilation groups
                  let did'5 : Unit := u'5
                  pure ()
                else do
                  let st'58 ← (if groups = (0 : Int) then do
                      let u'6 ← Shared.check_shape_forward_for0 E input weight bias stride padding dilation groups
                      let did'6 : Unit := u'6
                      pure ()
                    else do
                      let u'7 ← NL.pyGet weight (0 : Int)
                      let st'57 ← (if u'7 < groups then do
                          let u'8 ← Shared.check_shape_forward_for0 E input weight bias stride padding dilation groups
                          let did'7 : Unit := u'8
                          pure ()
                        else do
                          let u'9 ← NL.pyGet weight (0 : Int)
                          let u'10 ← NL.pyMod u'9 groups
                          let st'56 ← (if ¬(u'10 = (0 : Int)) then do
                              let u'11 ← Shared.check_shape_forward_for0 E input weight bias stride padding dilation groups
                              let did'8 : Unit := u'11
                              pure ()
                            else do
                              let u'12 ← NL.pyGet input (1 : Int)
                              let u'13 ← NL.pyGet weight (1 : Int)
                              let st'55 ← (if ¬(u'12 = (u'13 * groups)) then do
                                  let u'14 ← Shared.check_shape_forward_for0 E input weight bias stride padding dilation groups
                                  let did'9 : Unit := u'14
                                  pure ()
                                else do
                                  let u'15 ← NL.pyGet padding (0 : Int)
                                  let st'54 ← (if u'15 < (0 : Int) then do
                                      let u'16 ← Shared.check_shape_forward_for0 E input weight bias stride padding dilation groups
                                      let did'10 : Unit := u'16
                                      pure ()
                                    else do
                                      let u'17 ← NL.pyGet padding (1 : Int)
                                      let st'53 ← (if u'17 < (0 : Int) then do
                                          let u'18 ← Shared.check_shape_forward_for0 E input weight bias stride padding dilation groups
                                          let did'11 : Unit := u'18
                                          pure ()
                                        else do
                                          let u'19 ← NL.pyGet stride (0 : Int)
                                          let st'52 ← (if u'19 ≤ (0 : Int) then do
                                              let u'20 ← Shared.check_shape_forward_for0 E input weight bias stride padding dilation groups
                                              let did'12 : Unit := u'20
                                              pure ()
                                            else do
                                              let u'21 ← NL.pyGet stride (1 : Int)
                                              let st'51 ← (if u'21 ≤ (0 : Int) then do
                                                  let u'22 ← Shared.check_shape_forward_for0 E input weight bias stride padding dilation groups
                                                  let did'13 : Unit := u'22
                                                  pure ()
                                                else do
                                                  let st'50 ← (match bias with
                                                    | some got'14 => do
                                                      let u'25 ← (if (NL.len got'14) = (1 : Int) then (do
                                                        let u'23 ← NL.pyGet got'14 (0 : Int)
                                                        let u'24 ← NL.pyGet weight (0 : Int)
                                                        pure (decide (u'23 = u'24))) else pure false : NL.Res Bool)
                                                      let st'38 ← (if ¬(u'25 = true) then do
                                                          let u'26 ← New.check_shape_forward_for1 E input weight got'14 stride padding dilation groups
                                                          let did'15 : Unit := u'26
                                                          pure ()
                                                        else do
                                                          let u'27 ← NL.pyGet input (2 : Int)
                                                          let u'28 ← NL.pyGet padding (0 : Int)
                                                          let u'29 ← NL.pyGet dilation (0 : Int)
                                                          let u'30 ← NL.pyGet weight (2 : Int)
                                                          let u'35 ← (if (u'27 + ((2 : Int) * u'28)) ≤ (u'29 * (u'30 - (1 : Int))) then pure true else (do
                                                            let u'31 ← NL.pyGet input (3 : Int)
                                                            let u'32 ← NL.pyGet padding (1 : Int)
                                                            let u'33 ← NL.pyGet dilation (1 : Int)
                                                            let u'34 ← NL.pyGet weight (3 : Int)
                                                            pure (decide ((u'31 + ((2 : Int) * u'32)) ≤ (u'33 * (u'34 - (1 : Int)))))) : NL.Res Bool)
                                                          let st'37 ← (if u'35 = true then do
                                                              let u'36 ← New.check_shape_forward_for1 E input weight got'14 stride padding dilation groups
                                                              let did'16 : Unit := u'36
                                                              pure ()
                                                            else do
                                                              pure ())
                                                          pure ())
                                                      pure ()
                                                    | none => do
                                                      let u'39 ← NL.pyGet input (2 : Int)
                                                      let u'40 ← NL.pyGet padding (0 : Int)
                                                      let u'41 ← NL.pyGet dilation (0 : Int)
                                                      let u'42 ← NL.pyGet weight (2 : Int)
                                                      let u'47 ← (if (u'39 + ((2 : Int) * u'40)) ≤ (u'41 * (u'42 - (1 : Int))) then pure true else (do
                                                        let u'43 ← NL.pyGet input (3 : Int)
                                                        let u'44 ← NL.pyGet padding (1 : Int)
                                                        let u'45 ← NL.pyGet dilation (1 : Int)
                                                        let u'46 ← NL.pyGet weight (3 : Int)
                                                        pure (decide ((u'43 + ((2 : Int) * u'44)) ≤ (u'45 * (u'46 - (1 : Int)))))) : NL.Res Bool)
                                                      let st'49 ← (if u'47 = true then do
                                                          let u'48 ← Shared.check_shape_forward_for0 E input weight bias stride padding dilation groups
                                                          let did'17 : Unit := u'48
                                                          pure ()
                                                        else do
                                                          pure ())
                                                      pure ())
                                                  pure ())
                                              pure ())
                                          pure ())
                                      pure ())
                                  pure ())
                              pure ())
                          pure ())
                      pure ())
                  pure ())
              pure ())
          pure ())

def Rest {F : Type} [NL.Flt F] (E : Ext F) (input : (List Int)) (weight : (List Int)) (bias : (Option (List Int))) (stride : (List Int)) (padding : (List Int)) (dilation : (List Int)) (groups : Int) : NL.Res (List Int) := do
  let u'62 ← NL.pyGet input (0 : Int)
  let u'63 ← NL.pyGet weight (0 : Int)
  let u'64 ← NL.pyGet input (2 : Int)
  let u'65 ← NL.pyGet padding (0 : Int)
  let u'66 ← NL.pyGet dilation (0 : Int)
  let u'67 ← NL.pyGet weight (2 : Int)
  let u'68 ← NL.pyGet stride (0 : Int)
  let u'69 ← NL.pyFloorDiv (((u'64 + ((2 : Int) * u'65)) - (u'66 * (u'67 - (1 : Int)))) - (1 : Int)) u'68
  let u'70 ← NL.pyGet input (3 : Int)
  let u'71 ← NL.pyGet padding (1 : Int)
  let u'72 ← NL.pyGet dilation (1 : Int)
  let u'73 ← NL.pyGet weight (3 : Int)
  let u'74 ← NL.pyGet stride (1 : Int)
  let u'75 ← NL.pyFloorDiv (((u'70 + ((2 : Int) * u'71)) - (u'72 * (u'73 - (1 : Int)))) - (1 : Int)) u'74
  pure ([u'62, u'63, (u'69 + (1 : Int)), (u'75 + (1 : Int))] : (List Int))

theorem g20 (a b : Int) : pyGet [a, b] 0 = .ok a := rfl
theorem g21 (a b : Int) : pyGet [a, b] 1 = .ok b := rfl
theorem g40 (a b c d : Int) : pyGet [a, b, c, d] 0 = .ok a := rfl
theorem g41 (a b c d : Int) : pyGet [a, b, c, d] 1 = .ok b := rfl
theorem g42 (a b c d : Int) : pyGet [a, b, c, d] 2 = .ok c := rfl
theorem g43 (a b c d : Int) : pyGet [a, b, c, d] 3 = .ok d := rfl
theorem r4 (a b c d : Int) : pyRange 2 (len [a, b, c, d]) = [2, 3] := rfl

theorem two {xs : List Int} (h : len xs = 2) : ∃ a b, xs = [a, b] := by
  match xs with
  | [] => simp [len] at h
  | [_] => simp [len] at h
  | [a, b] => exact ⟨a, b, rfl⟩
  | _ :: _ :: _ :: ys => have := len_nonneg ys; simp only [len_cons] at h; omega

theorem four {xs : List Int} (h : len xs = 4) : ∃ a b c d, xs = [a, b, c, d] := by
  match xs with
  | [] => simp [len] at h
  | [_] => simp [len] at h
  | [_, _] => simp [len] at h
  | [_, _, _] => simp [len] at h
  | [a, b, c, d] => exact ⟨a, b, c, d, rfl⟩
  | _ :: _ :: _ :: _ :: _ :: ys => have := len_nonneg ys; simp only [len_cons] at h; omega

theorem unit_bind (x : Res Unit) : (x >>= fun _ => (.ok () : Res Unit)) = x := by cases x <;> rfl

theorem for1_eq {F : Type} [NL.Flt F] (E : Ext F) (input weight b stride padding dilation : List Int) (groups : Int) :
    New.check_shape_forward_for1 E input weight b stride padding dilation groups =
      Shared.check_shape_forward_for0 E input weight (some b) stride padding dilation groups := rfl

theorem cnn {F : Type} [NL.Flt F] (E : Ext F) (a b : Int) (ha : ¬ a < 0) (hb : ¬ b < 0) :
    Shared.check_non_negative E [a, b] = false := by
  simp [Shared.check_non_negative, ha, hb]

theorem check_ok {F : Type} [NL.Flt F] (E : Ext F) (i0 i1 i2 i3 w0 w1 w2 w3 : Int) (bias : Option (List Int)) (s0 s1 p0 p1 d0 d1 groups : Int)
    (hb : bias = none ∨ bias = some [w0]) (hg : ¬ groups = 0) (hw : ¬ w0 < groups) (hm : Int.fmod w0 groups = 0) (hi : i1 = w1 * groups)
    (hp0 : ¬ p0 < 0) (hp1 : ¬ p1 < 0) (hs0 : ¬ s0 ≤ 0) (hs1 : ¬ s1 ≤ 0)
    (h2 : ¬ i2 + 2 * p0 ≤ d0 * (w2 - 1)) (h3 : ¬ i3 + 2 * p1 ≤ d1 * (w3 - 1)) :
    Shared.check_shape_forward_for0 E [i0, i1, i2, i3] [w0, w1, w2, w3] bias [s0, s1] [p0, p1] [d0, d1] groups = .ok () := by
  have c1 := cnn E p0 p1 hp0 hp1
  have c2 := cnn E s0 s1 (by omega) (by omega)
  have c3 : ¬ i2 + 2 * p0 < d0 * (w2 - 1) + 1 := by omega
  have c4 : ¬ i3 + 2 * p1 < d1 * (w3 - 1) + 1 := by omega
  have c5 : pyMod w0 groups = .ok 0 := by rw [← hm]; exact if_neg hg
  have c6 : len [w0, w1, w2, w3] = len [i0, i1, i2, i3] := rfl
  have c7 : pyGet [w0] 0 = .ok w0 := rfl
  have c8 : len [w0] = 1 := rfl
  unfold Shared.check_shape_forward_for0
  rcases hb with rfl | rfl <;>
    simp only [c1, c2, c3, c4, c5, c6, c7, c8, hw, hi, r4, loopStep, Int.reduceSub, g20, g21, g40, g41, g42, g43, ok_bind, error_bind, pure_eq_ok, Bool.false_eq_true, if_false, if_true,
      not_true_eq_false, not_false_eq_true, decide_true]

theorem nested {F : Type} [NL.Flt F] (E : Ext F) (i0 i1 i2 i3 w0 w1 w2 w3 : Int) (bias : Option (List Int)) (stride padding dilation : List Int) (groups : Int) :
    Nested E [i0, i1, i2, i3] [w0, w1, w2, w3] bias stride padding dilation groups =
      Shared.check_shape_forward_for0 E [i0, i1, i2, i3] [w0, w1, w2, w3] bias stride padding dilation groups := by
  unfold Nested
  dsimp only
  simp only [g20, g21, g40, g41, g42, g43, ok_bind, error_bind, pure_eq_ok, unit_bind, for1_eq]
  by_cases h1 : ¬ len stride = 2
  · rw [if_pos h1]
  rw [if_neg h1]
  by_cases h2 : ¬ len padding = 2
  · rw [if_pos h2]
  rw [if_neg h2]
  by_cases h3 : ¬ len dilation = 2
  · rw [if_pos h3]
  rw [if_neg h3]
  obtain ⟨s0, s1, rfl⟩ := two (Decidable.not_not.mp h1)
  obtain ⟨p0, p1, rfl⟩ := two (Decidable.not_not.mp h2)
  obtain ⟨d0, d1, rfl⟩ := two (Decidable.not_not.mp h3)
  by_cases h4 : groups = 0
  · rw [if_pos h4]
  rw [if_neg h4]
  by_cases h5 : w0 < groups
  · rw [if_pos h5]
  rw [if_neg h5]
  have hm : pyMod w0 groups = .ok (Int.fmod w0 groups) := if_neg h4
  simp only [hm, g20, g21, g40, g41, g42, g43, ok_bind, error_bind, pure_eq_ok]
  by_cases h6 : ¬ Int.fmod w0 groups = 0
  · rw [if_pos h6]
  rw [if_neg h6]
  by_cases h7 : ¬ i1 = w1 * groups
  · rw [if_pos h7]
  rw [if_neg h7]
  by_cases h8 : p0 < 0
  · rw [if_pos h8]
  rw [if_neg h8]
  by_cases h9 : p1 < 0
  · rw [if_pos h9]
  rw [if_neg h9]
  by_cases h10 : s0 ≤ 0
  · rw [if_pos h10]
  rw [if_neg h10]
  by_cases h11 : s1 ≤ 0
  · rw [if_pos h11]
  rw [if_neg h11]
  have fin := fun hb => check_ok E i0 i1 i2 i3 w0 w1 w2 w3 bias s0 s1 p0 p1 d0 d1 groups hb h4 h5 (Decidable.not_not.mp h6)
    (Decidable.not_not.mp h7) h8 h9 h10 h11
  cases bias with
  | none =>
    have fin' := fin (.inl rfl)
    by_cases h12 : i2 + 2 * p0 ≤ d0 * (w2 - 1)
    · simp only [h12, if_true, ok_bind]
    by_cases h13 : i3 + 2 * p1 ≤ d1 * (w3 - 1)
    · simp only [h12, h13, if_true, if_false, ok_bind, decide_true]
    rw [fin' h12 h13]
    simp only [h12, h13, if_false, ok_bind, decide_false, Bool.false_eq_true]
  | some b =>
    by_cases hb1 : len b = 1
    · have : ∃ b0, b = [b0] := by
        match b with
        | [] => simp [len] at hb1
        | [b0] => exact ⟨b0, rfl⟩
        | _ :: _ :: ys => have := len_nonneg ys; simp only [len_cons] at hb1; omega
      obtain ⟨b0, rfl⟩ := this
      have g10 : pyGet [b0] 0 = .ok b0 := rfl
      by_cases hb2 : b0 = w0
      · subst hb2
        have fin' := fin (.inr rfl)
        by_cases h12 : i2 + 2 * p0 ≤ d0 * (w2 - 1)
        · simp only [hb1, g10, decide_true, not_true_eq_false, h12, if_true, if_false, ok_bind]
        by_cases h13 : i3 + 2 * p1 ≤ d1 * (w3 - 1)
        · simp only [hb1, g10, decide_true, not_true_eq_false, h12, h13, if_true, if_false, ok_bind]
        rw [fin' h12 h13]
        simp only [hb1, g10, decide_true, not_true_eq_false, h12, h13, if_true, if_false, ok_bind, decide_false, Bool.false_eq_true]
      · simp only [hb1, g10, hb2, decide_false, Bool.false_eq_true, not_false_eq_true, if_true, ok_bind]
    · simp only [hb1, if_false, Bool.false_eq_true, not_false_eq_true, if_true, ok_bind]

def NoOk {α : Type} (r : Res α) : Prop := ∀ a, r ≠ .ok a
theorem noOk_error {α : Type} (e : Err) : NoOk (.error e : Res α) := fun a h => ok_ne_error a e h.symm
theorem noOk_bind {α β : Type} (x : Res α) (f : α → Res β) (h : ∀ a, NoOk (f a)) : NoOk (x >>= f) := by
  cases x with
  | error e => exact noOk_error e
  | ok a => exact h a
theorem noOk_ite {α : Type} (c : Prop) [Decidable c] (x y : Res α) (hx : NoOk x) (hy : NoOk y) : NoOk (if c then x else y) := by
  split
  · exact hx
  · exact hy

theorem get_err {α β : Type} (xs : List α) (i : Int) : (pyGet xs i >>= fun _ => (.error .index : Res β)) = .error .index := by
  rcases get_cases xs i with h | ⟨x, h⟩ <;> rw [h] <;> rfl

theorem check_nil {F : Type} [NL.Flt F] (E : Ext F) (i0 i1 i2 i3 : Int) (weight : List Int) (bias : Option (List Int)) (stride padding : List Int) (groups : Int) :
    NoOk (Shared.check_shape_forward_for0 E [i0, i1, i2, i3] weight bias stride padding [] groups) := by
  unfold Shared.check_shape_forward_for0
  cases bias <;>
    simp only [r4, loopStep, Int.reduceSub, pyGet_nil, get_err, g20, g21, g40, g41, g42, g43, ok_bind, error_bind, pure_eq_ok] <;>
    repeat (first | exact noOk_error _ | apply noOk_ite | (apply noOk_bind; intro _))

theorem rest_eq {F : Type} [NL.Flt F] (E : Ext F) (i0 i1 i2 i3 : Int) (weight : List Int) (bias : Option (List Int)) (stride padding dilation : List Int) (groups : Int) :
    (Shared.check_shape_forward_for0 E [i0, i1, i2, i3] weight bias stride padding dilation groups >>= fun _ =>
        Rest E [i0, i1, i2, i3] weight bias stride padding dilation groups) =
      Old.conv_output_size E [i0, i1, i2, i3] weight bias stride padding dilation groups := by
  unfold Old.conv_output_size
  apply bind_congr_right
  intro u hu
  have hD : 0 < len dilation := by
    cases dilation with
    | nil => exact absurd hu (check_nil E i0 i1 i2 i3 weight bias stride padding groups u)
    | cons d ds => have := len_nonneg ds; simp only [len_cons]; omega
  unfold Rest
  simp only [r4, hD, decide_true, if_true, pass, foldlM_cons, foldlM_nil, bind_assoc, Int.reduceSub, ok_bind, error_bind, pure_eq_ok, bind_ok_right, List.nil_append, List.cons_append]

theorem main : Prog.Statement := by
  intro F _ E input weight bias stride padding dilation groups
  unfold New.conv2d Old.conv2d
  by_cases h1 : ¬ len weight = 4
  · rw [if_pos h1, if_pos h1]
  rw [if_neg h1, if_neg h1]
  by_cases h2 : ¬ len input = 4
  · rw [if_pos h2, if_pos h2]
  rw [if_neg h2, if_neg h2]
  obtain ⟨w0, w1, w2, w3, rfl⟩ := four (Decidable.not_not.mp h1)
  obtain ⟨i0, i1, i2, i3, rfl⟩ := four (Decidable.not_not.mp h2)
  refine Eq.trans (bind_left _ (nested E i0 i1 i2 i3 w0 w1 w2 w3 bias stride padding dilation groups)) ?_
  refine Eq.trans (rest_eq E i0 i1 i2 i3 _ bias stride padding dilation groups) ?_
  first
    | rfl
    | exact (bind_ok_right _).symm
