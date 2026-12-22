theorem get0 {α : Type} (x : α) (xs : List α) : pyGet (x :: xs) 0 = .ok x := by
  simp [pyGet, pyPos]

theorem lenne {α : Type} (xs : List α) : (len xs + 1 = 0) = False := by
  have := len_nonneg xs
  simp; omega

theorem pyGet_lt {α : Type} (xs : List α) (k : Nat) (h : k < xs.length) : pyGet xs (k : Int) = .ok xs[k] := by
  have h1 : (0 : Int) ≤ (k : Int) := by omega
  have h2 : (k : Int) < (xs.length : Int) := by omega
  simp [pyGet, pyPos, h]

theorem pyGet_mid {α : Type} (A : List α) (t : α) (T : List α) : pyGet (A ++ t :: T) (len A) = .ok t := by
  have h : A.length < (A ++ t :: T).length := by simp
  have := pyGet_lt (A ++ t :: T) A.length h
  simpa [len] using this

theorem slice_to {α : Type} (xs : List α) (k : Int) (h0 : 0 ≤ k) (h : k ≤ len xs) :
    pySlice xs none (some k) = xs.take k.toNat := by
  unfold len at h
  have : min k.toNat xs.length = k.toNat := by omega
  simp [pySlice, pyBound, h0, this]

theorem slice_from {α : Type} (xs : List α) (k : Int) (h0 : 0 ≤ k) (h : k ≤ len xs) :
    pySlice xs (some k) none = xs.drop k.toNat := by
  unfold len at h
  have : min k.toNat xs.length = k.toNat := by omega
  simp [pySlice, pyBound, h0, this]

theorem pyModify_mid {α : Type} (A : List α) (t : α) (T : List α) (f : α → Res α) :
    pyModify (A ++ t :: T) (len A) f = (f t >>= fun y => .ok (A ++ y :: T)) := by
  have h1 : (0 : Int) ≤ (A.length : Int) := by omega
  have h2 : (A.length : Int) < ((A ++ t :: T).length : Int) := by simp; omega
  have hp : pyPos (A ++ t :: T).length (len A) = some A.length := by
    unfold pyPos len
    rw [if_pos h1, if_pos h2]; simp
  have hs : ∀ y, (A ++ t :: T).set A.length y = A ++ y :: T := by
    intro y; induction A with
    | nil => rfl
    | cons a A ih => simp
  have hg : (A ++ t :: T)[A.length]? = some t := by simp
  unfold pyModify
  rw [hp]
  simp only [hg, hs, pure_eq_ok]

def strip : List Int → List Int
  | [] => []
  | x :: xs => if x = 0 then strip xs else x :: xs

theorem strip_len (xs : List Int) : (strip xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [strip]
  | cons x xs ih =>
    unfold strip
    split
    · simp; omega
    · simp

def stripBody : Int → Int → Res (Step Int Empty) := fun i cf => if ¬ (cf = 0) then .ok (.stop i) else .ok (.next (i + 1))

theorem strip_loop (f : List Int) : ∀ i : Int, ∃ j : Nat, loopStep stripBody i f = .ok (.inl (i + j)) ∧ f.drop j = strip f ∧ j ≤ f.length := by
  induction f with
  | nil => intro i; exact ⟨0, by simp [loopStep], rfl, by simp⟩
  | cons x xs ih =>
    intro i
    by_cases hx : x = 0
    · obtain ⟨j, h1, h2, h3⟩ := ih (i + 1)
      refine ⟨j + 1, ?_, ?_, by simp; omega⟩
      · have hb : stripBody i x = .ok (.next (i + 1)) := by simp [stripBody, hx]
        rw [loopStep, hb]
        show loopStep stripBody (i + 1) xs = _
        rw [h1]
        congr 2
        omega
      · simp [strip, hx, h2]
    · refine ⟨0, ?_, ?_, by simp⟩
      · have hb : stripBody i x = .ok (.stop i) := by simp [stripBody, hx]
        rw [loopStep, hb]
        simp
      · simp [strip, hx]

theorem strip_ok {F : Type} [Flt F] (E : Ext F) (f : List Int) (K : Option Unit) : Shared.dup_strip E f K = .ok (strip f) := by
  cases f with
  | nil => simp [Shared.dup_strip, strip]
  | cons x xs =>
    by_cases hx : x = 0
    · obtain ⟨j, h1, h2, h3⟩ := strip_loop (x :: xs) 0
      have hl : (len (x :: xs) = 0) = False := by rw [len_cons]; exact lenne xs
      unfold Shared.dup_strip
      simp only [hl, get0, hx, ok_bind, pure_eq_ok, not_false_eq_true, not_true_eq_false, if_false, decide_false, Bool.false_eq_true]
      rw [hx] at h1 h2 h3
      change (loopStep stripBody 0 (0 :: xs) >>= _) = _
      rw [h1, ok_bind]
      show Except.ok (pySlice (0 :: xs) (some (0 + (j : Int))) none) = _
      rw [slice_from _ _ (by omega) (by unfold len; omega)]
      have : (0 + (j : Int)).toNat = j := by omega
      rw [this, h2]
    · simp [Shared.dup_strip, get0, lenne, hx, strip]


/-! the copies of the old functions -/

theorem sub_dup {F : Type} [Flt F] (E : Ext F) (f g : List Int) (K : Unit) : New.dup_sub E f g K = Old.dup_sub E f g K := by
  unfold New.dup_sub Old.dup_sub; rfl
theorem add_dup {F : Type} [Flt F] (E : Ext F) (f g : List Int) (K : Unit) : New.dup_add_for2 E f g K = Old.dup_add_for1 E f g K := by
  unfold New.dup_add_for2 Old.dup_add_for1; rfl
theorem deg_dup {F : Type} [Flt F] (E : Ext F) (f : List Int) : New.dup_degree_for1 E f = Old.dup_degree_for0 E f := rfl
theorem mul_dup {F : Type} [Flt F] (E : Ext F) (f g : List Int) (K : Unit) : New.dup_mul E f g K = Old.dup_mul E f g K := by
  unfold New.dup_mul Old.dup_mul
  apply recur_congr
  intro self a
  first
    | rfl
    | simp only [sub_dup, add_dup, deg_dup]
theorem submul_dup {F : Type} [Flt F] (E : Ext F) (f g h : List Int) (K : Unit) : New.dup_sub_mul E f g h K = Old.dup_sub_mul E f g h K := by
  unfold New.dup_sub_mul Old.dup_sub_mul
  simp only [mul_dup, sub_dup]
theorem div_dup {F : Type} [Flt F] (E : Ext F) (f g : List Int) (K : Unit) : New.dup_div E f g K = Old.dup_div E f g K := by
  unfold New.dup_div Old.dup_div New.dup_rr_div Old.dup_rr_div
  simp only [sub_dup, deg_dup]
  rfl

/-! one step of the division -/

theorem sub_same {F : Type} [Flt F] (E : Ext F) (x y : Int) (xs ys : List Int) (K : Unit) (h : xs.length = ys.length) :
    Old.dup_sub E (x :: xs) (y :: ys) K = .ok (strip ((List.zip (x :: xs) (y :: ys)).map fun p => p.1 - p.2)) := by
  have h1 : (len (x :: xs) = 0) = False := by rw [len_cons]; exact lenne xs
  have h2 : (len (y :: ys) = 0) = False := by rw [len_cons]; exact lenne ys
  have h3 : (len (x :: xs) - 1 = len (y :: ys) - 1) = True := eq_true (by simp [len, h])
  unfold Old.dup_sub Old.dup_degree_for0
  simp only [h1, h2, h3, strip_ok, pure_eq_ok, ok_bind, not_false_eq_true, not_true_eq_false, if_false, if_true]

theorem term_ne {F : Type} [Flt F] (E : Ext F) (y : Int) (ys : List Int) (c i : Int) (K : Unit) (hc : ¬ c = 0) :
    Shared.dup_mul_term E (y :: ys) c i K = ((y :: ys).map fun x => x * c) ++ List.replicate (Int.toNat i) 0 := by
  have h1 : (len (y :: ys) = 0) = False := by rw [len_cons]; exact lenne ys
  simp only [Shared.dup_mul_term, h1, hc, not_false_eq_true, not_true_eq_false, or_self, if_false]

theorem LC_cons {F : Type} [Flt F] (E : Ext F) (x : Int) (xs : List Int) (K : Unit) : Shared.dup_LC E (x :: xs) K = .ok x := by
  have h1 : (len (x :: xs) = 0) = False := by rw [len_cons]; exact lenne xs
  unfold Shared.dup_LC
  simp only [h1, get0, pure_eq_ok, ok_bind, not_false_eq_true, not_true_eq_false, if_false]

/-- The remainder after one step, with its leading zeros. -/
def row (c : Int) (t W : List Int) : List Int := ((List.zip W t).map fun p => p.1 - c * p.2) ++ W.drop t.length

theorem row_len (c : Int) (t W : List Int) (h : t.length ≤ W.length) : (row c t W).length = W.length := by
  simp [row]; omega

theorem zip_zero (W : List Int) : (List.zip W (List.replicate W.length 0)).map (fun p => p.1 - p.2) = W := by
  induction W with
  | nil => rfl
  | cons x W ih => simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, List.map_cons, ih, Int.sub_zero]

theorem zip_row (c : Int) (k : Nat) (t : List Int) : ∀ W, W.length = t.length + k →
    (List.zip W ((t.map fun x => x * c) ++ List.replicate k 0)).map (fun p => p.1 - p.2) = row c t W := by
  induction t with
  | nil =>
    intro W h
    have : k = W.length := by simp at h; omega
    subst this
    simp only [row, List.map_nil, List.nil_append, List.zip_nil_right, List.length_nil, List.drop_zero]
    exact zip_zero W
  | cons b t ih =>
    intro W h
    cases W with
    | nil => simp at h; omega
    | cons x W =>
      have h' : W.length = t.length + k := by simp at h; omega
      have e := ih W h'
      unfold row at e ⊢
      simp only [List.map_cons, List.cons_append, List.zip_cons_cons, List.length_cons, List.drop_succ_cons, e]
      rw [Int.mul_comm b c]

theorem sub_row {F : Type} [Flt F] (E : Ext F) (c lg : Int) (t W : List Int) (k : Nat) (K : Unit) (hc : ¬ c = 0)
    (h : W.length = t.length + k) :
    Old.dup_sub E (c * lg :: W) (Shared.dup_mul_term E (lg :: t) c (k : Int) K) K = .ok (strip (row c t W)) := by
  rw [term_ne E _ _ _ _ K hc]
  simp only [List.map_cons, List.cons_append, Int.toNat_natCast]
  rw [sub_same E _ _ _ _ K (by simp; omega)]
  simp only [List.zip_cons_cons, List.map_cons]
  rw [zip_row c k t W h]
  have h0 : c * lg - lg * c = 0 := by rw [Int.mul_comm]; omega
  rw [h0]
  simp [strip]

theorem add_first {F : Type} [Flt F] (E : Ext F) (c : Int) (k : Nat) (K : Unit) (hc : ¬ c = 0) :
    Shared.dup_add_term E [] c (k : Int) K = .ok (c :: List.replicate k 0) := by
  have hc' := eq_false hc
  have h1 : ((k : Int) = len ([] : List Int) - 1) = False := eq_false (by rw [len_nil]; omega)
  have h2 : (len ([] : List Int) ≤ (k : Int)) = True := eq_true (by rw [len_nil]; omega)
  have h3 : Int.toNat ((k : Int) - len ([] : List Int)) = k := by rw [len_nil]; omega
  unfold Shared.dup_add_term
  simp only [hc', h1, h2, h3, pure_eq_ok, not_false_eq_true, not_true_eq_false, if_false, if_true, List.append_nil]
  rfl

theorem add_later {F : Type} [Flt F] (E : Ext F) (A : List Int) (c : Int) (k : Nat) (K : Unit) (hc : ¬ c = 0) (hA : A ≠ []) :
    Shared.dup_add_term E (A ++ 0 :: List.replicate k 0) c (k : Int) K = .ok (A ++ c :: List.replicate k 0) := by
  have hc' := eq_false hc
  have pA : 0 < A.length := List.length_pos_iff.mpr hA
  have hl : len (A ++ 0 :: List.replicate k 0) = (A.length : Int) + 1 + k := by
    simp only [len, List.length_append, List.length_cons, List.length_replicate]; omega
  have h1 : ((k : Int) = (A.length : Int) + 1 + k - 1) = False := eq_false (by omega)
  have h2 : ((A.length : Int) + 1 + k ≤ (k : Int)) = False := eq_false (by omega)
  have h3 : (A.length : Int) + 1 + k - k - 1 = len A := by unfold len; omega
  have h4 : pySlice (A ++ 0 :: List.replicate k 0) none (some (len A)) = A := by
    rw [slice_to _ _ (len_nonneg A) (by rw [hl]; unfold len; omega)]
    have : (len A).toNat = A.length := by unfold len; omega
    rw [this]; simp
  have h5 : pySlice (A ++ 0 :: List.replicate k 0) (some (len A + 1)) none = List.replicate k 0 := by
    rw [slice_from _ _ (by have := len_nonneg A; omega) (by rw [hl]; unfold len; omega)]
    have : (len A + 1).toNat = A.length + 1 := by unfold len; omega
    rw [this, show A ++ 0 :: List.replicate k 0 = (A ++ [0]) ++ List.replicate k 0 by simp]
    exact List.drop_left' (by simp)
  unfold Shared.dup_add_term
  simp only [hc', hl, h1, h2, h3, h4, h5, pyGet_mid, ok_bind, pure_eq_ok, not_false_eq_true, not_true_eq_false, if_false]
  simp

/-! both loops -/

abbrev SO := List Int × List Int × Int
abbrev SN := List Int × List Int
abbrev QR := List Int × List Int

def OB {F : Type} [Flt F] (E : Ext F) (g : List Int) (lg : Int) (K : Unit) : SO → Res (Step SO QR) := fun s =>
  Shared.dup_LC E s.2.1 K >>= fun a => pyMod a lg >>= fun u =>
    if ¬ (u = 0) then .ok (.stop (s.1, s.2.1, s.2.2))
    else E.ring_exquo a lg >>= fun c =>
      Shared.dup_add_term E s.1 c (s.2.2 - (len g - 1)) K >>= fun q =>
        Old.dup_sub E s.2.1 (Shared.dup_mul_term E g c (s.2.2 - (len g - 1)) K) K >>= fun r =>
          if len r - 1 < len g - 1 then .ok (.stop (q, r, len r - 1))
          else if ¬ (len r - 1 < s.2.2) then
            ((.error (.other "PolynomialDivisionFailed") : Res QR) >>= fun u => .ok (.ret u))
          else .ok (.next (q, r, len r - 1))

def NB {F : Type} [Flt F] (E : Ext F) (f g t : List Int) (lg : Int) (X : Res QR) : SN → Res (Step SN QR) := fun s =>
  pyGet s.2 0 >>= fun a =>
    (if ¬ ¬ (a = 0) then .ok true else pyMod a lg >>= fun u => .ok (decide (¬ (u = 0)))) >>= fun (b : Bool) =>
      if b = true then X >>= fun u => .ok (.ret u)
      else E.ring_exquo a lg >>= fun c =>
        if ¬ (c * lg = a) then X >>= fun u => .ok (.ret u)
        else pyModify s.1 (len f - len s.2) (fun _ => .ok c) >>= fun q =>
          (.ok (strip (((List.zip (pySlice s.2 (some 1) none) t).map fun p => p.1 - c * p.2) ++ pySlice s.2 (some (len g - 1 + 1)) none)) : Res (List Int)) >>= fun r =>
            if len r ≤ len g - 1 then .ok (.stop (q, r)) else .ok (.next (q, r))

def finO : SO ⊕ QR → Res QR := fun st => match st with | .inl s => .ok (s.1, s.2.1) | .inr r => .ok r
def finN : SN ⊕ QR → Res QR := fun st => match st with | .inl s => .ok (s.1, s.2) | .inr r => .ok r

theorem ret_run {σ : Type} (B : σ → Res (Step σ QR)) (X : Res QR) (s : σ) (h : B s = (X >>= fun u => .ok (.ret u))) :
    whileStep B s = (X >>= fun u => .ok (.inr u)) := by
  rw [whileStep_unfold, h]
  cases X <;> rfl

theorem loops {F : Type} [Flt F] (E : Ext F) (f t : List Int) (lg : Int) (X : Res QR) (K : Unit) (hl : ¬ lg = 0) (N : Nat) :
    ∀ (r A qo : List Int) (k : Nat), r.length ≤ N → r.length = t.length + 1 + k → A.length + r.length = f.length →
      (∀ c, ¬ c = 0 → Shared.dup_add_term E qo c (k : Int) K = .ok (A ++ c :: List.replicate k 0)) →
      (whileStep (NB E f (lg :: t) t lg X) (A ++ 0 :: List.replicate k 0, r) = (X >>= fun u => .ok (.inr u))) ∨
      ((whileStep (NB E f (lg :: t) t lg X) (A ++ 0 :: List.replicate k 0, r) >>= finN) =
        (whileStep (OB E (lg :: t) lg K) (qo, r, len r - 1) >>= finO)) := by
  induction N with
  | zero => intro r A qo k h1 h2; omega
  | succ N ih =>
    intro r A qo k h1 h2 h3 hq
    cases r with
    | nil => simp at h2; omega
    | cons a W =>
      have hW : W.length = t.length + k := by simp at h2; omega
      by_cases ha : a = 0
      · left
        apply ret_run
        have ha' := eq_true ha
        unfold NB
        simp only [get0, ok_bind, ha', not_true_eq_false, not_false_eq_true, if_true]
      have ha' := eq_false ha
      have hm : pyMod a lg = .ok (Int.fmod a lg) := by simp [pyMod, hl]
      by_cases hu : Int.fmod a lg = 0
      case neg =>
        left
        apply ret_run
        have hu' := eq_false hu
        unfold NB
        simp only [get0, ok_bind, ha', hm, hu', not_true_eq_false, not_false_eq_true, if_false, if_true, decide_true]
      have hu' := eq_true hu
      cases hx : E.ring_exquo a lg with
      | error e =>
        right
        have e1 : NB E f (lg :: t) t lg X (A ++ 0 :: List.replicate k 0, a :: W) = .error e := by
          unfold NB
          simp only [get0, ok_bind, ha', hm, hu', hx, error_bind, not_true_eq_false, not_false_eq_true, if_false, decide_false, Bool.false_eq_true]
        have e2 : OB E (lg :: t) lg K (qo, a :: W, len (a :: W) - 1) = .error e := by
          unfold OB
          simp only [LC_cons, ok_bind, hm, hu', hx, error_bind, not_true_eq_false, if_false]
        rw [whileStep_unfold, e1, whileStep_unfold, e2]
        rfl
      | ok c =>
        by_cases hcl : c * lg = a
        case neg =>
          left
          apply ret_run
          have hcl' := eq_false hcl
          unfold NB
          simp only [get0, ok_bind, ha', hm, hu', hx, hcl', not_true_eq_false, not_false_eq_true, if_false, if_true, decide_false, Bool.false_eq_true]
        have hc : ¬ c = 0 := by
          intro h0
          apply ha
          rw [← hcl, h0, Int.zero_mul]
        have pr := row_len c t W (by omega)
        have ps := strip_len (row c t W)
        have hpos : len f - len (a :: W) = len A := by simp only [List.length_cons] at h3; simp only [len, List.length_cons]; omega
        have hj : len (a :: W) - 1 - (len (lg :: t) - 1) = (k : Int) := by simp only [len, List.length_cons]; omega
        have s1 : pySlice (a :: W) (some 1) none = W := by
          rw [slice_from _ _ (by omega) (by simp only [len, List.length_cons]; omega)]; rfl
        have s2 : pySlice (a :: W) (some (len (lg :: t) - 1 + 1)) none = W.drop t.length := by
          have e : len (lg :: t) - 1 + 1 = ((t.length + 1 : Nat) : Int) := by simp only [len, List.length_cons]; omega
          rw [e, slice_from _ _ (by omega) (by simp only [len, List.length_cons]; omega)]
          rfl
        have hcl' := eq_true hcl
        have e1 : NB E f (lg :: t) t lg X (A ++ 0 :: List.replicate k 0, a :: W) =
            if len (strip (row c t W)) ≤ len (lg :: t) - 1 then .ok (.stop (A ++ c :: List.replicate k 0, strip (row c t W)))
            else .ok (.next (A ++ c :: List.replicate k 0, strip (row c t W))) := by
          unfold NB
          simp only [get0, ok_bind, ha', hm, hu', hx, hcl', hpos, pyModify_mid, s1, s2, not_true_eq_false, not_false_eq_true, if_false, decide_false, Bool.false_eq_true]
          rfl
        have e2 : OB E (lg :: t) lg K (qo, a :: W, len (a :: W) - 1) =
            if len (strip (row c t W)) - 1 < len (lg :: t) - 1 then
              .ok (.stop (A ++ c :: List.replicate k 0, strip (row c t W), len (strip (row c t W)) - 1))
            else .ok (.next (A ++ c :: List.replicate k 0, strip (row c t W), len (strip (row c t W)) - 1)) := by
          have hsub := sub_row E c lg t W k K hc hW
          rw [hcl] at hsub
          have hlt : (len (strip (row c t W)) - 1 < len (a :: W) - 1) = True :=
            eq_true (by simp only [len, List.length_cons]; omega)
          unfold OB
          simp only [LC_cons, ok_bind, hm, hu', hx, hj, hq c hc, hsub, hlt, not_true_eq_false, if_false]
        rw [whileStep_unfold (NB E f (lg :: t) t lg X), e1, whileStep_unfold (OB E (lg :: t) lg K), e2]
        by_cases hend : len (strip (row c t W)) ≤ len (lg :: t) - 1
        · rw [if_pos hend, if_pos (by omega)]
          exact .inr rfl
        · rw [if_neg hend, if_neg (by omega)]
          simp only [len, List.length_cons] at hend
          obtain ⟨k', hk'⟩ := Nat.le.dest (show t.length + 1 ≤ (strip (row c t W)).length by omega)
          have hA' : A ++ c :: List.replicate k 0 =
              (A ++ c :: List.replicate (k - (k' + 1)) 0) ++ 0 :: List.replicate k' 0 := by
            have : List.replicate k (0 : Int) = List.replicate (k - (k' + 1)) 0 ++ List.replicate (k' + 1) 0 := by
              rw [List.replicate_append_replicate]
              congr 1
              omega
            rw [this, List.replicate_succ]
            simp
          simp only [List.length_cons] at h1 h3
          have hne : A ++ c :: List.replicate (k - (k' + 1)) 0 ≠ [] := by simp
          have := ih (strip (row c t W)) (A ++ c :: List.replicate (k - (k' + 1)) 0) (A ++ c :: List.replicate k 0) k'
            (by omega) hk'.symm (by simp only [List.length_append, List.length_cons, List.length_replicate]; omega) (by
              intro c' hc'
              rw [hA']
              exact add_later E _ c' k' K hc' hne)
          rw [← hA'] at this
          exact this

theorem slice_tail (lg : Int) (t : List Int) : pySlice (lg :: t) (some 1) none = t := by
  rw [slice_from _ _ (by omega) (by simp only [len, List.length_cons]; omega)]; rfl

theorem div_eq {F : Type} [Flt F] (E : Ext F) (f g : List Int) (K : Unit) :
    New._dup_zz_monic_div_for3 E f g K = Old.dup_div E f g K := by
  unfold New._dup_zz_monic_div_for3
  simp only [pure_eq_ok, bind_ok_right, strip_ok, div_dup]
  by_cases h1 : len f ≤ len g - 1
  · have h1' := eq_true h1
    simp only [h1', if_true, ok_bind]
  have h1' := eq_false h1
  cases g with
  | nil =>
    have h2 : (len ([] : List Int) - 1 < 0) = True := eq_true (by rw [len_nil]; omega)
    simp only [h1', h2, if_true, if_false, ok_bind]
  | cons lg t =>
    have pt := len_nonneg t
    have h2 : (len (lg :: t) - 1 < 0) = False := eq_false (by rw [len_cons]; omega)
    by_cases hl : lg = 0
    · have hl' := eq_true hl
      simp only [h1', h2, get0, hl', if_true, if_false, ok_bind, not_true_eq_false, not_false_eq_true, decide_true]
    have hl' := eq_false hl
    simp only [h1', h2, get0, hl', if_false, ok_bind, not_true_eq_false, not_false_eq_true, decide_false, Bool.false_eq_true, slice_tail]
    obtain ⟨k, hk⟩ := Nat.le.dest (show t.length + 1 ≤ f.length by simp only [len, List.length_cons] at h1; omega)
    have hrep : List.replicate (Int.toNat (len f - (len (lg :: t) - 1))) (0 : Int) = [] ++ 0 :: List.replicate k 0 := by
      have : Int.toNat (len f - (len (lg :: t) - 1)) = k + 1 := by simp only [len, List.length_cons]; omega
      rw [this, List.replicate_succ]
      rfl
    have hold : Old.dup_div E f (lg :: t) K = (whileStep (OB E (lg :: t) lg K) ([], f, len f - 1) >>= finO) := by
      have h3 : (len (lg :: t) = 0) = False := by rw [len_cons]; exact lenne t
      have h4 : (len f - 1 < len (lg :: t) - 1) = False := eq_false (by omega)
      unfold Old.dup_div Old.dup_rr_div Old.dup_degree_for0
      simp only [pure_eq_ok, bind_ok_right, h3, h4, LC_cons, ok_bind, if_false, not_true_eq_false, not_false_eq_true]
      rfl
    rw [hrep]
    change (whileStep (NB E f (lg :: t) t lg (Old.dup_div E f (lg :: t) K)) ([] ++ 0 :: List.replicate k 0, f) >>= finN) = _
    rcases loops E f t lg (Old.dup_div E f (lg :: t) K) K hl f.length f [] [] k (Nat.le_refl _) hk.symm (by simp)
      (fun c hc => add_first E c k K hc) with h | h
    · rw [h]
      cases Old.dup_div E f (lg :: t) K <;> rfl
    · rw [h, hold]

theorem step_eq {F : Type} [Flt F] (E : Ext F) (m : Int) (f g h s t : List Int) (K : Unit) :
    New._dup_zz_hensel_lift_step_for0 E m f g h s t K = Old.dup_zz_hensel_step E m f g h s t K := by
  unfold New._dup_zz_hensel_lift_step_for0 Old.dup_zz_hensel_step
  simp only [div_eq, mul_dup, submul_dup, sub_dup, add_dup]

theorem main : Prog.Statement := by
  intro F _ E p f f_list l K _
  unfold New.dup_zz_hensel_lift Old.dup_zz_hensel_lift
  apply recur_congr
  intro self a
  simp only [step_eq]
