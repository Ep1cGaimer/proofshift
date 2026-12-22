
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

def Gen {F : Type} [NL.Flt F] (E : Ext F) (input : (List Int)) (weight : (List Int)) (bias : (Option (List Int))) (stride : (List Int)) (padding : (List Int)) (dilation : (List Int)) (transposed : Bool) (output_padding : (List Int)) (groups : Int) : NL.Res (List Int) := do
  let dim : Int := (NL.len input)
  let dilations : Int := (NL.len dilation)
  let output_paddings : Int := (NL.len output_padding)
  let u'62 ← NL.pyGet input (0 : Int)
  let u'65 ← (if transposed = true then (do
    let u'63 ← NL.pyGet weight (1 : Int)
    pure (u'63 * groups)) else (do
    let u'64 ← NL.pyGet weight (0 : Int)
    pure u'64) : NL.Res Int)
  let output_size : (List Int) := ([u'62, u'65] : (List Int))
  let st'67 ← List.foldlM (m := NL.Res) (fun st'66 d => do
      let output_size := st'66
      let i : Int := (d - (2 : Int))
      let u'69 ← (if (0 : Int) < dilations then (do
        let u'68 ← NL.pyGet dilation i
        pure u'68) else pure (1 : Int) : NL.Res Int)
      let u'70 ← NL.pyGet weight d
      let kernel : Int := ((u'69 * (u'70 - (1 : Int))) + (1 : Int))
      let u'72 ← (if (0 : Int) < output_paddings then (do
        let u'71 ← NL.pyGet output_padding i
        pure u'71) else pure (0 : Int) : NL.Res Int)
      let extra : Int := u'72
      let st'80 ← (if transposed = true then do
          let u'73 ← NL.pyGet input d
          let u'74 ← NL.pyGet stride i
          let u'75 ← NL.pyGet padding i
          let output_size : (List Int) := (output_size ++ ([(((((u'73 - (1 : Int)) * u'74) - ((2 : Int) * u'75)) + kernel) + extra)] : (List Int)))
          pure (output_size)
        else do
          let u'76 ← NL.pyGet input d
          let u'77 ← NL.pyGet padding i
          let u'78 ← NL.pyGet stride i
          let u'79 ← NL.pyFloorDiv ((u'76 + ((2 : Int) * u'77)) - kernel) u'78
          let output_size : (List Int) := (output_size ++ ([(u'79 + (1 : Int))] : (List Int)))
          pure (output_size))
      let output_size := st'80
      pure (output_size)) (output_size) (NL.pyRange (2 : Int) dim)
  let output_size := st'67
  pure output_size

theorem gen {F : Type} [NL.Flt F] (E : Ext F) (input : (List Int)) (weight : (List Int)) (bias : (Option (List Int))) (stride : (List Int)) (padding : (List Int)) (dilation : (List Int)) (transposed : Bool) (output_padding : (List Int)) (groups : Int) :
    Gen E input weight bias stride padding dilation transposed output_padding groups = Old.conv_forwards E input weight bias stride padding dilation transposed output_padding groups := by
  unfold Gen Old.conv_forwards
  dsimp only
  rcases get_cases input 0 with h0 | ⟨a, h0⟩
  · simp only [h0, error_bind]
  cases transposed with
  | true =>
    rcases get_cases weight 1 with h1 | ⟨b, h1⟩
    · simp only [h0, h1, ok_bind, error_bind, pure_eq_ok, bind_ok_right, if_true, if_false, Bool.false_eq_true, decide_eq_true_eq, List.nil_append, List.cons_append]
    simp only [h0, h1, ok_bind, error_bind, pure_eq_ok, bind_ok_right, if_true, if_false, Bool.false_eq_true, decide_eq_true_eq, List.nil_append, List.cons_append]
    apply foldlM_congr
    intro s d _
    by_cases hD : 0 < len dilation <;> by_cases hO : 0 < len output_padding <;>
      rcases get_cases dilation (d - 2) with g1 | ⟨x1, g1⟩ <;> rcases get_cases output_padding (d - 2) with g2 | ⟨x2, g2⟩ <;>
      rcases get_cases weight d with g3 | ⟨x3, g3⟩ <;> rcases get_cases input d with g4 | ⟨x4, g4⟩ <;>
      rcases get_cases stride (d - 2) with g5 | ⟨x5, g5⟩ <;> rcases get_cases padding (d - 2) with g6 | ⟨x6, g6⟩ <;>
      simp only [hD, hO, g1, g2, g3, g4, g5, g6, ok_bind, error_bind, pure_eq_ok, bind_ok_right, if_true, if_false, Bool.false_eq_true, decide_eq_true_eq, List.nil_append, List.cons_append] <;>
      (refine congrArg (fun z => Except.ok (s ++ [z])) ?_; omega)
  | false =>
    rcases get_cases weight 0 with h1 | ⟨b, h1⟩
    · simp only [h0, h1, ok_bind, error_bind, pure_eq_ok, bind_ok_right, if_true, if_false, Bool.false_eq_true, decide_eq_true_eq, List.nil_append, List.cons_append]
    simp only [h0, h1, ok_bind, error_bind, pure_eq_ok, bind_ok_right, if_true, if_false, Bool.false_eq_true, decide_eq_true_eq, List.nil_append, List.cons_append]
    apply foldlM_congr
    intro s d _
    by_cases hD : 0 < len dilation <;> by_cases hO : 0 < len output_padding <;>
      rcases get_cases dilation (d - 2) with g1 | ⟨x1, g1⟩ <;> rcases get_cases output_padding (d - 2) with g2 | ⟨x2, g2⟩ <;>
      rcases get_cases weight d with g3 | ⟨x3, g3⟩ <;> rcases get_cases input d with g4 | ⟨x4, g4⟩ <;>
      rcases get_cases stride (d - 2) with g5 | ⟨x5, g5⟩ <;> rcases get_cases padding (d - 2) with g6 | ⟨x6, g6⟩ <;>
      simp only [hD, hO, g1, g2, g3, g4, g5, g6, ok_bind, error_bind, pure_eq_ok, bind_ok_right, if_true, if_false, Bool.false_eq_true, decide_eq_true_eq, List.nil_append, List.cons_append]

theorem main : Prog.Statement := by
  intro F _ E input weight bias stride padding dilation transposed output_padding groups
  by_cases hc : (¬(transposed = true)) ∧ ((len dilation = (len input - (2 : Int))) ∧ ((len output_padding = (0 : Int)) ∨ (len output_padding = len dilation)))
  · have ht : transposed = false := by
      cases transposed with
      | false => rfl
      | true => exact absurd rfl hc.1
    by_cases h4 : len input = 4
    · have hr : pyRange 2 (len input) = [2, 3] := by rw [h4]; rfl
      have hD : 0 < len dilation := by omega
      unfold New.conv_forwards Old.conv_forwards
      dsimp only
      rw [if_pos hc]
      rw [if_pos h4]
      by_cases hO : 0 < len output_padding
      · have hO' : len output_padding = len dilation := by omega
        obtain ⟨o2, ho2⟩ := get_ok output_padding 0 (by omega) (by omega)
        obtain ⟨o3, ho3⟩ := get_ok output_padding 1 (by omega) (by omega)
        simp only [hO, ho2, ho3, hr, ht, hD, pass, foldlM_cons, foldlM_nil, bind_assoc, Int.reduceSub, ok_bind, error_bind, pure_eq_ok, bind_ok_right, if_true, if_false, Bool.false_eq_true, decide_eq_true_eq, List.nil_append, List.cons_append]
      · simp only [hO, hr, ht, hD, pass, foldlM_cons, foldlM_nil, bind_assoc, Int.reduceSub, ok_bind, error_bind, pure_eq_ok, bind_ok_right, if_true, if_false, Bool.false_eq_true, decide_eq_true_eq, List.nil_append, List.cons_append]
    by_cases h3 : len input = 3
    · have hr : pyRange 2 (len input) = [2] := by rw [h3]; rfl
      have hD : 0 < len dilation := by omega
      unfold New.conv_forwards Old.conv_forwards
      dsimp only
      rw [if_pos hc]
      rw [if_neg h4]; rw [if_pos h3]
      by_cases hO : 0 < len output_padding
      · have hO' : len output_padding = len dilation := by omega
        obtain ⟨o2, ho2⟩ := get_ok output_padding 0 (by omega) (by omega)
        simp only [hO, ho2, hr, ht, hD, pass, foldlM_cons, foldlM_nil, bind_assoc, Int.reduceSub, ok_bind, error_bind, pure_eq_ok, bind_ok_right, if_true, if_false, Bool.false_eq_true, decide_eq_true_eq, List.nil_append, List.cons_append]
      · simp only [hO, hr, ht, hD, pass, foldlM_cons, foldlM_nil, bind_assoc, Int.reduceSub, ok_bind, error_bind, pure_eq_ok, bind_ok_right, if_true, if_false, Bool.false_eq_true, decide_eq_true_eq, List.nil_append, List.cons_append]
    by_cases h5 : len input = 5
    · have hr : pyRange 2 (len input) = [2, 3, 4] := by rw [h5]; rfl
      have hD : 0 < len dilation := by omega
      unfold New.conv_forwards Old.conv_forwards
      dsimp only
      rw [if_pos hc]
      rw [if_neg h4]; rw [if_neg h3]; rw [if_pos h5]
      by_cases hO : 0 < len output_padding
      · have hO' : len output_padding = len dilation := by omega
        obtain ⟨o2, ho2⟩ := get_ok output_padding 0 (by omega) (by omega)
        obtain ⟨o3, ho3⟩ := get_ok output_padding 1 (by omega) (by omega)
        obtain ⟨o4, ho4⟩ := get_ok output_padding 2 (by omega) (by omega)
        simp only [hO, ho2, ho3, ho4, hr, ht, hD, pass, foldlM_cons, foldlM_nil, bind_assoc, Int.reduceSub, ok_bind, error_bind, pure_eq_ok, bind_ok_right, if_true, if_false, Bool.false_eq_true, decide_eq_true_eq, List.nil_append, List.cons_append]
      · simp only [hO, hr, ht, hD, pass, foldlM_cons, foldlM_nil, bind_assoc, Int.reduceSub, ok_bind, error_bind, pure_eq_ok, bind_ok_right, if_true, if_false, Bool.false_eq_true, decide_eq_true_eq, List.nil_append, List.cons_append]
    · refine Eq.trans ?_ (gen E input weight bias stride padding dilation transposed output_padding groups)
      unfold New.conv_forwards Gen
      dsimp only
      rw [if_pos hc, if_neg h4, if_neg h3, if_neg h5]
  · refine Eq.trans ?_ (gen E input weight bias stride padding dilation transposed output_padding groups)
    unfold New.conv_forwards Gen
    dsimp only
    rw [if_neg hc]
