theorem get0 (a : Int) (t : List Int) : pyGet (a :: t) (0 : Int) = .ok a := by
  unfold pyGet pyPos
  rw [if_pos (by omega), if_pos (by simp only [List.length_cons]; omega)]
  rfl

theorem lne (a : Int) (t : List Int) : ¬ (len (a :: t) = (0 : Int)) := by
  simp only [len, List.length_cons]; omega

theorem getk {α : Type} (xs : List α) (k : Nat) (h : k < xs.length) : pyGet xs (k : Int) = .ok xs[k] := by
  have h1 : pyPos xs.length (k : Int) = some k := by
    unfold pyPos
    rw [if_pos (by omega), if_pos (by omega)]
    simp
  simp [pyGet, h1, h]

theorem mapM_snoc {α β : Type} (f : α → Res β) (xs : List α) (y : α) :
    List.mapM (m := Res) f (xs ++ [y]) = (List.mapM (m := Res) f xs >>= fun l => f y >>= fun z => .ok (l ++ [z])) := by
  induction xs with
  | nil =>
    rw [List.nil_append, mapM_cons', mapM_nil']
    cases f y <;> rfl
  | cons x xs ih =>
    rw [List.cons_append, mapM_cons', mapM_cons', ih]
    cases f x with
    | error e => rfl
    | ok a =>
      cases List.mapM (m := Res) f xs with
      | error e => rfl
      | ok l => cases f y <;> rfl

theorem bind_eq_ok {α β : Type} {x : Res α} {f : α → Res β} {b : β} (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => first | (exact absurd h (by simp)) | (cases h)
  | ok a => exact ⟨a, rfl, h⟩

theorem while_eq {σ ρ : Type} (I : σ → Prop) {f g : σ → Res (Step σ ρ)} (s : σ) (h0 : I s)
    (step : ∀ s, I s → f s = g s ∧ ∀ s', g s = .ok (.next s') → I s') : whileStep f s = whileStep g s := by
  have h := whileStep_rel (f := f) (g := g) (fun a b => a = b ∧ I a) (fun a b => a = b) s s ⟨rfl, h0⟩ (by
    intro a b hab
    obtain ⟨hab, hi⟩ := hab
    subst hab
    obtain ⟨he, hn⟩ := step a hi
    rw [he]
    cases hg : g a with
    | error e => exact .error
    | ok st =>
      cases st with
      | next s' => exact .next ⟨rfl, hn s' hg⟩
      | stop s' => exact .stop rfl
      | ret r => exact .ret rfl)
  rcases h with ⟨s', t', a, b, c⟩ | ⟨r, a, b⟩ | ⟨e, a, b⟩
  · rw [a, b, c]
  · rw [a, b]
  · rw [a, b]

theorem bind_left {α β : Type} {x y : Res α} (f : α → Res β) (h : x = y) : (x >>= f) = (y >>= f) := by rw [h]

theorem slice_from {α : Type} (xs : List α) (k : Nat) : pySlice xs (some (k : Int)) (none : Option Int) = xs.drop k := by
  simp only [pySlice, pyBound, List.take_length]
  rw [if_pos (by omega), Int.toNat_natCast]
  by_cases h : k ≤ xs.length
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega), List.drop_length, List.drop_eq_nil_of_le (by omega)]

theorem zip_zero (r : List Int) :
    List.map (fun p : Int × Int => p.1 - p.2) (List.zip r (List.replicate r.length 0)) = r := by
  induction r with
  | nil => rfl
  | cons a t ih => simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, List.map_cons, ih, Int.sub_zero]

theorem zip_pad (c : Int) (g r : List Int) (h : g.length ≤ r.length) :
    List.map (fun p : Int × Int => p.1 - p.2) (List.zip r (List.map (fun x => x * c) g ++ List.replicate (r.length - g.length) 0))
      = List.map (fun p : Int × Int => p.1 - p.2 * c) (List.zip r g) ++ r.drop g.length := by
  induction g generalizing r with
  | nil => simpa using zip_zero r
  | cons b g ih =>
    cases r with
    | nil => simp at h
    | cons a r =>
      have := ih r (by simpa using h)
      simp only [List.length_cons, Nat.add_sub_add_right, List.map_cons, List.cons_append, List.zip_cons_cons, List.drop_succ_cons, this]

theorem sub_step {F : Type} [NL.Flt F] (E : Ext F) (a b : Int) (r g : List Int) (c j : Int) (K : Unit)
    (hl : g.length ≤ r.length) (hj : j = (r.length : Int) - g.length) :
    Old.dup_sub E (a :: r) (Old.dup_mul_term E (b :: g) c j K) K
      = if ¬(c = 0) then New._dup_div_step E (a :: r) (b :: g) c K else .ok (a :: r) := by
  by_cases hc : c = 0
  · subst hc
    simp only [Old.dup_mul_term, Old.dup_sub, lne, len_nil, not_true_eq_false, not_false_eq_true, true_or, if_true, if_false, pure_eq_ok]
  · have hm : Old.dup_mul_term E (b :: g) c j K
        = List.map (fun x => x * c) (b :: g) ++ List.replicate ((a :: r).length - (b :: g).length) 0 := by
      have hn : Int.toNat j = (a :: r).length - (b :: g).length := by
        simp only [List.length_cons]; omega
      simp only [Old.dup_mul_term, lne, hc, not_true_eq_false, not_false_eq_true, or_self, if_false, hn]
    have hle : (b :: g).length ≤ (a :: r).length := by simp only [List.length_cons]; omega
    have z := zip_pad c (b :: g) (a :: r) hle
    rw [hm]
    have hh : ¬ (len (List.map (fun x => x * c) (b :: g) ++ List.replicate ((a :: r).length - (b :: g).length) 0) = 0) := by
      simp only [len, List.length_append, List.length_map, List.length_cons]; omega
    have hd : len (a :: r) - 1
        = len (List.map (fun x => x * c) (b :: g) ++ List.replicate ((a :: r).length - (b :: g).length) 0) - 1 := by
      simp only [len, List.length_append, List.length_map, List.length_replicate, List.length_cons]; omega
    have hs : pySlice (a :: r) (some (len (b :: g))) (none : Option Int) = (a :: r).drop (b :: g).length := slice_from _ _
    generalize List.map (fun x => x * c) (b :: g) ++ List.replicate ((a :: r).length - (b :: g).length) 0 = h at *
    unfold Old.dup_sub Old.dup_degree_for0 New._dup_div_step
    simp only [lne, hh, hd, hc, not_true_eq_false, not_false_eq_true, if_true, if_false, pure_eq_ok, bind_ok_right, hs]
    first
      | rw [z]
      | (rw [← z])
      | exact congrArg (fun l => Shared.dup_strip E l (some K)) z

theorem div_eq {F : Type} [NL.Flt F] (E : Ext F) (f g : List Int) (K : Unit) :
    New._dup_div_ring E f g K = Old.dup_rr_div E f g K := by
  unfold New._dup_div_ring Old.dup_rr_div
  cases g with
  | nil => simp only [len_nil, not_true_eq_false, not_false_eq_true, if_true, error_bind]
  | cons b g =>
    simp only [Old.dup_LC, Old.dup_degree_for0, lne, get0, not_true_eq_false, not_false_eq_true, if_false, pure_eq_ok, ok_bind, bind_ok_right,
      error_bind]
    by_cases hd : len f - 1 < len (b :: g) - 1
    · simp only [hd, if_true]
    · simp only [hd, if_false]
      refine bind_left _ ?_
      refine while_eq (fun s => len s.2.1 = s.2.2 + 1 ∧ len (b :: g) - 1 ≤ s.2.2) _ ⟨by simp only []; omega, by simp only []; omega⟩ ?_
      intro s hi
      obtain ⟨q, r, dr⟩ := s
      obtain ⟨h1, h2⟩ := hi
      simp only at h1 h2
      cases r with
      | nil => simp only [len_nil] at h1; have := len_nonneg g; simp only [len_cons] at h2; omega
      | cons a r =>
        have hl : g.length ≤ r.length := by simp only [len, List.length_cons] at h1 h2; omega
        have hj : dr - (len (b :: g) - 1) = (r.length : Int) - g.length := by simp only [len, List.length_cons] at h1 ⊢; omega
        have sub := fun c => sub_step E a b r g c (dr - (len (b :: g) - 1)) K hl hj
        simp only [lne, get0, not_true_eq_false, not_false_eq_true, if_false, ok_bind, sub]
        refine ⟨?_, ?_⟩
        · first
            | rfl
            | trace_state
        · intro s' h
          obtain ⟨u, _, h⟩ := bind_eq_ok h
          split at h
          · first | (exact absurd h (by simp)) | (cases h)
          · obtain ⟨c, _, h⟩ := bind_eq_ok h
            obtain ⟨q', _, h⟩ := bind_eq_ok h
            obtain ⟨r', _, h⟩ := bind_eq_ok h
            by_cases h3 : len r' - 1 < len (b :: g) - 1
            · simp only [h3, if_true] at h
              first | (exact absurd h (by simp)) | (cases h)
            · simp only [h3, if_false] at h
              by_cases h4 : len r' - 1 < dr
              · simp only [h4, not_true_eq_false, if_false] at h
                simp only [Except.ok.injEq, Step.next.injEq] at h
                subst h
                refine ⟨?_, ?_⟩
                · simp only []; omega
                · simp only []; omega
              · simp only [h4, not_false_eq_true, if_true] at h
                first | (exact absurd h (by simp)) | (cases h)

theorem main : Prog.Statement := by
  intro F _ E f g K
  unfold New.dup_div New._dup_div_ints Old.dup_div
  first
    | exact div_eq E f g K
    | (simp only [pure_eq_ok, bind_ok_right]; exact div_eq E f g K)
