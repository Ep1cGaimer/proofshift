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

theorem len1 {α : Type} {xs : List α} (h : len xs = 1) : ∃ x, xs = [x] := by
  rcases xs with _ | ⟨x, _ | ⟨y, t⟩⟩
  · first | (simp [len] at h; done) | (simp [len] at h; omega)
  · exact ⟨x, rfl⟩
  · first | (simp [len] at h; done) | (simp [len] at h; omega)

theorem len2 {α : Type} {xs : List α} (h : len xs = 2) : ∃ x y, xs = [x, y] := by
  rcases xs with _ | ⟨x, t⟩
  · first | (simp [len] at h; done) | (simp [len] at h; omega)
  · rw [len_cons] at h
    obtain ⟨y, rfl⟩ := len1 (xs := t) (by omega)
    exact ⟨x, y, rfl⟩

theorem len3 {α : Type} {xs : List α} (h : len xs = 3) : ∃ x y z, xs = [x, y, z] := by
  rcases xs with _ | ⟨x, t⟩
  · first | (simp [len] at h; done) | (simp [len] at h; omega)
  · rw [len_cons] at h
    obtain ⟨y, z, rfl⟩ := len2 (xs := t) (by omega)
    exact ⟨x, y, z, rfl⟩

theorem len4 {α : Type} {xs : List α} (h : len xs = 4) : ∃ x y z w, xs = [x, y, z, w] := by
  rcases xs with _ | ⟨x, t⟩
  · first | (simp [len] at h; done) | (simp [len] at h; omega)
  · rw [len_cons] at h
    obtain ⟨y, z, w, rfl⟩ := len3 (xs := t) (by omega)
    exact ⟨x, y, z, w, rfl⟩

theorem two_items (xs : List Int) (h : len xs = 1 ∨ len xs = 2) : ∃ a b, pyGet xs 0 = .ok a ∧ pyGet xs (len xs - 1) = .ok b ∧
    (if len xs = 1 then (Except.ok a : Res Int) else pyGet xs 1) = .ok b := by
  rcases h with h | h
  · obtain ⟨x, rfl⟩ := len1 h
    exact ⟨x, x, rfl, rfl, rfl⟩
  · obtain ⟨x, y, rfl⟩ := len2 h
    exact ⟨x, y, rfl, rfl, rfl⟩

theorem stride_items (xs : List Int) (kH kW : Int) (h : len xs = 0 ∨ len xs = 1 ∨ len xs = 2) : ∃ a b,
    (if 0 < len xs then pyGet xs 0 else (Except.ok kH : Res Int)) = .ok a ∧
    (if 0 < len xs then pyGet xs (len xs - 1) else (Except.ok kW : Res Int)) = .ok b ∧
    (if len xs = 0 then (Except.ok kH : Res Int) else pyGet xs 0) = .ok a ∧
    (if len xs = 0 then (Except.ok kW : Res Int) else if len xs = 1 then (Except.ok a : Res Int) else pyGet xs 1) = .ok b := by
  rcases h with h | h | h
  · have e := len_eq_zero.mp h
    subst e
    exact ⟨kH, kW, rfl, rfl, rfl, rfl⟩
  · obtain ⟨x, rfl⟩ := len1 h
    exact ⟨x, x, rfl, rfl, rfl, rfl⟩
  · obtain ⟨x, y, rfl⟩ := len2 h
    exact ⟨x, y, rfl, rfl, rfl, rfl⟩

theorem f2 (k : Int) : pyFloorDiv k 2 = .ok (Int.fdiv k 2) := by
  have h : ¬ (2 : Int) = 0 := by decide
  simp only [pyFloorDiv, if_neg h]

theorem pool_zero {F : Type} [Flt F] (E : Prog.Ext F) (I K p s d : Int) (c : Bool) (h : s = 0) :
    Prog.Shared.pooling_output_shape E I K p s d c = .error (.other "AssertionError") := by
  simp only [Prog.Shared.pooling_output_shape, if_pos h, error_bind]

theorem pool_some {F : Type} [Flt F] (E : Prog.Ext F) (I K p s d : Int) (c : Bool) (h : ¬ s = 0) :
    ∃ r, Prog.Shared.pooling_output_shape E I K p s d c = .ok r := by
  simp only [Prog.Shared.pooling_output_shape, Prog.Shared.pooling_output_shape_pad_lr, Prog.Shared.div_rtn, if_neg h, pyFloorDiv,
    pure_eq_ok, ok_bind]
  exact ⟨_, rfl⟩

theorem pool_false {F : Type} [Flt F] (E : Prog.Ext F) (I K p s d : Int) (h : ¬ s = 0) :
    ∃ q, pyFloorDiv (I + 2 * p - d * (K - 1) - 1) s = .ok q ∧ Prog.Shared.pooling_output_shape E I K p s d false = .ok (q + 1) := by
  have e1 : I + p + p - d * (K - 1) - 1 + 0 = I + 2 * p - d * (K - 1) - 1 := by omega
  refine ⟨Int.fdiv (I + 2 * p - d * (K - 1) - 1) s, ?_, ?_⟩
  · simp only [pyFloorDiv, if_neg h]
  · simp only [Prog.Shared.pooling_output_shape, Prog.Shared.pooling_output_shape_pad_lr, Prog.Shared.div_rtn, if_neg h, pyFloorDiv,
      pure_eq_ok, ok_bind, Bool.false_eq_true, reduceIte, e1]

theorem check3 {F : Type} [Flt F] {E : Prog.Ext F} {P H W kH kW dH dW pH pW lH lW oH oW : Int}
    (a1 : 0 < kH) (a2 : 0 < kW) (a3 : 0 < dH) (a4 : 0 < dW) (a5 : 0 < lH) (a6 : 0 < lW)
    (a7 : pH ≤ Int.fdiv kH 2) (a8 : pW ≤ Int.fdiv kW 2) (a9 : 1 ≤ oH) (a10 : 1 ≤ oW) (a11 : ¬ P = 0) (a12 : ¬ H = 0) (a13 : ¬ W = 0) :
    Prog.Shared.pool2d_shape_check_for0 E [P, H, W] kH kW dH dW pH pW lH lW P H W oH oW = .ok () := by
  have g0 : pyGet [P, H, W] 0 = .ok P := rfl
  have g1 : pyGet [P, H, W] 1 = .ok H := rfl
  have g2 : pyGet [P, H, W] 2 = .ok W := rfl
  have gl : len [P, H, W] = 3 := rfl
  simp only [Prog.Shared.pool2d_shape_check_for0, gl, g0, g1, g2, f2, ok_bind, pure_eq_ok, bind_ok_right, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
    and_self, and_true, true_and, not_true_eq_false, not_false_eq_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, reduceIte, Int.reduceEq]

theorem check4 {F : Type} [Flt F] {E : Prog.Ext F} {n P H W kH kW dH dW pH pW lH lW oH oW : Int}
    (a1 : 0 < kH) (a2 : 0 < kW) (a3 : 0 < dH) (a4 : 0 < dW) (a5 : 0 < lH) (a6 : 0 < lW)
    (a7 : pH ≤ Int.fdiv kH 2) (a8 : pW ≤ Int.fdiv kW 2) (a9 : 1 ≤ oH) (a10 : 1 ≤ oW) (a11 : ¬ P = 0) (a12 : ¬ H = 0) (a13 : ¬ W = 0) :
    Prog.Shared.pool2d_shape_check_for0 E [n, P, H, W] kH kW dH dW pH pW lH lW P H W oH oW = .ok () := by
  have g0 : pyGet [n, P, H, W] 0 = .ok n := rfl
  have g1 : pyGet [n, P, H, W] 1 = .ok P := rfl
  have g2 : pyGet [n, P, H, W] 2 = .ok H := rfl
  have g3 : pyGet [n, P, H, W] 3 = .ok W := rfl
  have gl : len [n, P, H, W] = 4 := rfl
  simp only [Prog.Shared.pool2d_shape_check_for0, gl, g0, g1, g2, g3, f2, ok_bind, pure_eq_ok, bind_ok_right, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
    and_self, and_true, true_and, not_true_eq_false, not_false_eq_true, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false, reduceIte, Int.reduceEq]

theorem main : Prog.Statement := by
  intro F _ E input ks st pad dil cm
  simp only [New.max_pool2d, Old.max_pool2d, pure_eq_ok, bind_ok_right, error_bind]
  by_cases hk : len ks = 1 ∨ len ks = 2
  · obtain ⟨kH, kW, k0, k1, k2⟩ := two_items ks hk
    simp only [if_neg (not_not_intro hk), k0, k1, k2, ok_bind]
    by_cases hs : len st = 0 ∨ len st = 1 ∨ len st = 2
    · obtain ⟨dH, dW, s0, s1, s2, s3⟩ := stride_items st kH kW hs
      simp only [if_neg (not_not_intro hs), s0, s1, s2, s3, ok_bind]
      by_cases hp : len pad = 1 ∨ len pad = 2
      · obtain ⟨pH, pW, p0, p1, p2⟩ := two_items pad hp
        simp only [if_neg (not_not_intro hp), p0, p1, p2, ok_bind]
        by_cases hd : len dil = 1 ∨ len dil = 2
        · obtain ⟨lH, lW, l0, l1, l2⟩ := two_items dil hd
          simp only [if_neg (not_not_intro hd), l0, l1, l2, ok_bind]
          by_cases h3 : len input = 3
          · obtain ⟨P, H, W, rfl⟩ := len3 h3
            have g0 : ∀ a b c : Int, pyGet [a, b, c] (-3) = .ok a := fun _ _ _ => rfl
            have g1 : ∀ a b c : Int, pyGet [a, b, c] (-2) = .ok b := fun _ _ _ => rfl
            have g2 : ∀ a b c : Int, pyGet [a, b, c] (-1) = .ok c := fun _ _ _ => rfl
            have gl : ∀ a b c : Int, len [a, b, c] = 3 := fun _ _ _ => rfl
            have gc : ¬¬((3 : Int) = 3 ∨ (3 : Int) = 4) := by decide
            have gn : ¬((3 : Int) = 4) := by decide
            simp only [gl, if_neg gc, if_neg gn, g0, g1, g2, ok_bind, reduceIte]
            by_cases dz : dH = 0 ∨ dW = 0
            · simp only [if_pos dz]
              by_cases z : dH = 0
              · rw [pool_zero E H kH pH dH lH cm z]
                first | done | rfl
              · have z' : dW = 0 := by omega
                obtain ⟨r, hr⟩ := pool_some E H kH pH dH lH cm z
                rw [hr, ok_bind, pool_zero E W kW pW dW lW cm z']
                first | done | rfl
            · have z1 : ¬ dH = 0 := by omega
              have z2 : ¬ dW = 0 := by omega
              simp only [if_neg dz]
              cases cm with
              | true =>
                obtain ⟨oH, rH⟩ := pool_some E H kH pH dH lH true z1
                obtain ⟨oW, rW⟩ := pool_some E W kW pW dW lW true z2
                simp only [rH, rW, ok_bind, reduceIte]
                by_cases c1 : kH ≤ 0
                · simp only [if_pos c1, ok_bind, bind_assoc, reduceIte]
                simp only [if_neg c1, ok_bind, f2]
                by_cases c2 : kW ≤ 0
                · simp only [if_pos c2, ok_bind, bind_assoc, reduceIte]
                simp only [if_neg c2, ok_bind, f2]
                by_cases c3 : dH < 0
                · simp only [if_pos c3, ok_bind, bind_assoc, reduceIte]
                simp only [if_neg c3, ok_bind, f2]
                by_cases c4 : dW < 0
                · simp only [if_pos c4, ok_bind, bind_assoc, reduceIte]
                simp only [if_neg c4, ok_bind, f2]
                by_cases c5 : lH ≤ 0
                · simp only [if_pos c5, ok_bind, bind_assoc, reduceIte]
                simp only [if_neg c5, ok_bind, f2]
                by_cases c6 : lW ≤ 0
                · simp only [if_pos c6, ok_bind, bind_assoc, reduceIte]
                simp only [if_neg c6, ok_bind, f2]
                by_cases c7 : Int.fdiv kH 2 < pH
                · simp only [if_pos c7, ok_bind, bind_assoc, reduceIte]
                simp only [if_neg c7, ok_bind, f2]
                by_cases c8 : Int.fdiv kW 2 < pW ∨ oH < 1 ∨ oW < 1 ∨ P = 0 ∨ H = 0 ∨ W = 0
                · simp only [decide_eq_true c8, ok_bind, bind_assoc, reduceIte]
                simp only [decide_eq_false c8, ok_bind, Bool.false_eq_true, reduceIte]
                rw [check3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
                first | done | rfl
              | false =>
                obtain ⟨qH, fH, rH⟩ := pool_false E H kH pH dH lH z1
                obtain ⟨qW, fW, rW⟩ := pool_false E W kW pW dW lW z2
                simp only [rH, rW, fH, fW, ok_bind, Bool.false_eq_true, reduceIte]
                generalize qH + 1 = oH
                generalize qW + 1 = oW
                by_cases c1 : kH ≤ 0
                · simp only [if_pos c1, ok_bind, bind_assoc, reduceIte]
                simp only [if_neg c1, ok_bind, f2]
                by_cases c2 : kW ≤ 0
                · simp only [if_pos c2, ok_bind, bind_assoc, reduceIte]
                simp only [if_neg c2, ok_bind, f2]
                by_cases c3 : dH < 0
                · simp only [if_pos c3, ok_bind, bind_assoc, reduceIte]
                simp only [if_neg c3, ok_bind, f2]
                by_cases c4 : dW < 0
                · simp only [if_pos c4, ok_bind, bind_assoc, reduceIte]
                simp only [if_neg c4, ok_bind, f2]
                by_cases c5 : lH ≤ 0
                · simp only [if_pos c5, ok_bind, bind_assoc, reduceIte]
                simp only [if_neg c5, ok_bind, f2]
                by_cases c6 : lW ≤ 0
                · simp only [if_pos c6, ok_bind, bind_assoc, reduceIte]
                simp only [if_neg c6, ok_bind, f2]
                by_cases c7 : Int.fdiv kH 2 < pH
                · simp only [if_pos c7, ok_bind, bind_assoc, reduceIte]
                simp only [if_neg c7, ok_bind, f2]
                by_cases c8 : Int.fdiv kW 2 < pW ∨ oH < 1 ∨ oW < 1 ∨ P = 0 ∨ H = 0 ∨ W = 0
                · simp only [decide_eq_true c8, ok_bind, bind_assoc, reduceIte]
                simp only [decide_eq_false c8, ok_bind, Bool.false_eq_true, reduceIte]
                rw [check3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
                first | done | rfl
          · by_cases h4 : len input = 4
            · obtain ⟨n, P, H, W, rfl⟩ := len4 h4
              have g0 : ∀ n a b c : Int, pyGet [n, a, b, c] (-3) = .ok a := fun _ _ _ _ => rfl
              have g1 : ∀ n a b c : Int, pyGet [n, a, b, c] (-2) = .ok b := fun _ _ _ _ => rfl
              have g2 : ∀ n a b c : Int, pyGet [n, a, b, c] (-1) = .ok c := fun _ _ _ _ => rfl
              have g3 : ∀ n a b c : Int, pyGet [n, a, b, c] (-4) = .ok n := fun _ _ _ _ => rfl
              have g4 : ∀ n a b c : Int, pyGet [n, a, b, c] 0 = .ok n := fun _ _ _ _ => rfl
              have gl : ∀ n a b c : Int, len [n, a, b, c] = 4 := fun _ _ _ _ => rfl
              have gc : ¬¬((4 : Int) = 3 ∨ (4 : Int) = 4) := by decide
              have gn : ¬((4 : Int) = 3) := by decide
              simp only [gl, if_neg gc, if_neg gn, g0, g1, g2, g3, g4, ok_bind, reduceIte]
              by_cases dz : dH = 0 ∨ dW = 0
              · simp only [if_pos dz]
                by_cases z : dH = 0
                · rw [pool_zero E H kH pH dH lH cm z]
                  first | done | rfl
                · have z' : dW = 0 := by omega
                  obtain ⟨r, hr⟩ := pool_some E H kH pH dH lH cm z
                  rw [hr, ok_bind, pool_zero E W kW pW dW lW cm z']
                  first | done | rfl
              · have z1 : ¬ dH = 0 := by omega
                have z2 : ¬ dW = 0 := by omega
                simp only [if_neg dz]
                cases cm with
                | true =>
                  obtain ⟨oH, rH⟩ := pool_some E H kH pH dH lH true z1
                  obtain ⟨oW, rW⟩ := pool_some E W kW pW dW lW true z2
                  simp only [rH, rW, ok_bind, reduceIte]
                  by_cases c1 : kH ≤ 0
                  · simp only [if_pos c1, ok_bind, bind_assoc, reduceIte]
                  simp only [if_neg c1, ok_bind, f2]
                  by_cases c2 : kW ≤ 0
                  · simp only [if_pos c2, ok_bind, bind_assoc, reduceIte]
                  simp only [if_neg c2, ok_bind, f2]
                  by_cases c3 : dH < 0
                  · simp only [if_pos c3, ok_bind, bind_assoc, reduceIte]
                  simp only [if_neg c3, ok_bind, f2]
                  by_cases c4 : dW < 0
                  · simp only [if_pos c4, ok_bind, bind_assoc, reduceIte]
                  simp only [if_neg c4, ok_bind, f2]
                  by_cases c5 : lH ≤ 0
                  · simp only [if_pos c5, ok_bind, bind_assoc, reduceIte]
                  simp only [if_neg c5, ok_bind, f2]
                  by_cases c6 : lW ≤ 0
                  · simp only [if_pos c6, ok_bind, bind_assoc, reduceIte]
                  simp only [if_neg c6, ok_bind, f2]
                  by_cases c7 : Int.fdiv kH 2 < pH
                  · simp only [if_pos c7, ok_bind, bind_assoc, reduceIte]
                  simp only [if_neg c7, ok_bind, f2]
                  by_cases c8 : Int.fdiv kW 2 < pW ∨ oH < 1 ∨ oW < 1 ∨ P = 0 ∨ H = 0 ∨ W = 0
                  · simp only [decide_eq_true c8, ok_bind, bind_assoc, reduceIte]
                  simp only [decide_eq_false c8, ok_bind, Bool.false_eq_true, reduceIte]
                  rw [check4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
                  first | done | rfl
                | false =>
                  obtain ⟨qH, fH, rH⟩ := pool_false E H kH pH dH lH z1
                  obtain ⟨qW, fW, rW⟩ := pool_false E W kW pW dW lW z2
                  simp only [rH, rW, fH, fW, ok_bind, Bool.false_eq_true, reduceIte]
                  generalize qH + 1 = oH
                  generalize qW + 1 = oW
                  by_cases c1 : kH ≤ 0
                  · simp only [if_pos c1, ok_bind, bind_assoc, reduceIte]
                  simp only [if_neg c1, ok_bind, f2]
                  by_cases c2 : kW ≤ 0
                  · simp only [if_pos c2, ok_bind, bind_assoc, reduceIte]
                  simp only [if_neg c2, ok_bind, f2]
                  by_cases c3 : dH < 0
                  · simp only [if_pos c3, ok_bind, bind_assoc, reduceIte]
                  simp only [if_neg c3, ok_bind, f2]
                  by_cases c4 : dW < 0
                  · simp only [if_pos c4, ok_bind, bind_assoc, reduceIte]
                  simp only [if_neg c4, ok_bind, f2]
                  by_cases c5 : lH ≤ 0
                  · simp only [if_pos c5, ok_bind, bind_assoc, reduceIte]
                  simp only [if_neg c5, ok_bind, f2]
                  by_cases c6 : lW ≤ 0
                  · simp only [if_pos c6, ok_bind, bind_assoc, reduceIte]
                  simp only [if_neg c6, ok_bind, f2]
                  by_cases c7 : Int.fdiv kH 2 < pH
                  · simp only [if_pos c7, ok_bind, bind_assoc, reduceIte]
                  simp only [if_neg c7, ok_bind, f2]
                  by_cases c8 : Int.fdiv kW 2 < pW ∨ oH < 1 ∨ oW < 1 ∨ P = 0 ∨ H = 0 ∨ W = 0
                  · simp only [decide_eq_true c8, ok_bind, bind_assoc, reduceIte]
                  simp only [decide_eq_false c8, ok_bind, Bool.false_eq_true, reduceIte]
                  rw [check4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
                  first | done | rfl
            · have nn : ¬ (len input = 3 ∨ len input = 4) := by omega
              simp only [if_pos nn]
        · simp only [if_pos hd]
      · simp only [if_pos hp]
    · simp only [if_pos hs]
  · simp only [if_pos hk]
