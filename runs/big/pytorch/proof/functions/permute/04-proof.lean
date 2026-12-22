theorem wrap_step2 {F : Type} [NL.Flt F] (E : Ext F) (dim n : Int) :
    (if dim < (0 : Int) ∨ n ≤ dim then (Shared.maybe_wrap_dim E dim n true >>= fun u => pure u)
      else pure dim : NL.Res Int) = Shared.maybe_wrap_dim E dim n true := by
  by_cases h : (dim < (0 : Int) ∨ n ≤ dim)
  · rw [if_pos h]; simp
  · rw [if_neg h]
    have h1 : ¬ n ≤ 0 := by omega
    have h2 : ¬ (dim < -n ∨ n - 1 < dim) := by omega
    have h3 : ¬ dim < 0 := by omega
    unfold Shared.maybe_wrap_dim
    simp only [h1, h2, h3, if_false, pure_eq_ok]

theorem wrap_step3 {F : Type} [NL.Flt F] (E : Ext F) (dim n : Int) :
    (if dim < (0 : Int) ∨ n ≤ dim then Shared.maybe_wrap_dim E dim n true
      else pure dim : NL.Res Int) = Shared.maybe_wrap_dim E dim n true := by
  have h := wrap_step2 E dim n
  simp only [pure_eq_ok, bind_ok_right] at h ⊢
  exact h

theorem pyGet_nat {α : Type} (xs : List α) (k : Nat) :
    pyGet xs (k : Int) = match xs[k]? with | some x => .ok x | none => .error .index := by
  by_cases h : k < xs.length
  · simp [pyGet, pyPos, h]
  · have h' : xs[k]? = none := by simp; omega
    simp [pyGet, pyPos, h]

theorem enum_range {α : Type} (xs : List α) : pyRange 0 (len xs) = (pyEnum xs).map Prod.fst := by
  apply List.ext_getElem
  · simp [pyRange, pyEnum, len]
  · intro i h1 h2
    simp [pyRange, pyEnum]

theorem enum_mem {α : Type} {xs : List α} {p : Int × α} (h : p ∈ pyEnum xs) :
    pyGet xs p.1 = .ok p.2 ∧ 0 ≤ p.1 ∧ p.1 < len xs := by
  simp only [pyEnum, List.mem_map] at h
  obtain ⟨⟨x, k⟩, hk, rfl⟩ := h
  have hk' : xs[k]? = some x := List.mem_zipIdx_iff_getElem?.mp hk
  have hlt : k < xs.length := (List.getElem?_eq_some_iff.mp hk').1
  refine ⟨?_, by simp, by simp [len]; omega⟩
  show pyGet xs (k : Int) = .ok x
  rw [pyGet_nat, hk']

theorem foldlM_range_enum {α σ : Type} (xs : List α) (f : σ → Int → Res σ) (g : σ → Int × α → Res σ) (s : σ)
    (h : ∀ s i x, pyGet xs i = .ok x → 0 ≤ i → i < len xs → f s i = g s (i, x)) :
    List.foldlM (m := Res) f s (pyRange 0 (len xs)) = List.foldlM (m := Res) g s (pyEnum xs) := by
  rw [enum_range, List.foldlM_map]
  apply foldlM_congr
  rintro s ⟨i, x⟩ hx
  obtain ⟨h1, h2, h3⟩ := enum_mem hx
  exact h s i x h1 h2 h3

theorem enum_snd {α : Type} (xs : List α) : (pyEnum xs).map Prod.snd = xs := by
  apply List.ext_getElem
  · simp [pyEnum]
  · intro i h1 h2
    simp [pyEnum]

theorem foldlM_range_list {α σ : Type} (xs : List α) (f : σ → Int → Res σ) (g : σ → α → Res σ) (s : σ)
    (h : ∀ s i x, pyGet xs i = .ok x → f s i = g s x) :
    List.foldlM (m := Res) f s (pyRange 0 (len xs)) = List.foldlM (m := Res) g s xs := by
  rw [foldlM_range_enum xs f (fun s p => g s p.2) s (fun s i x hx _ _ => h s i x hx)]
  have e := List.foldlM_map (m := Res) (f := Prod.snd) (g := g) (l := pyEnum xs) (init := s)
  rw [enum_snd] at e
  exact e.symm

theorem bind_left {α β : Type} {x y : Res α} (f : α → Res β) (h : x = y) : (x >>= f) = (y >>= f) := by rw [h]

theorem range_mem {a b x : Int} (h : x ∈ pyRange a b) : a ≤ x ∧ x < b := by
  simp only [pyRange, List.mem_map, List.mem_range] at h
  obtain ⟨k, hk, rfl⟩ := h
  omega

theorem pyGet_in {α : Type} (xs : List α) (i : Int) (h0 : 0 ≤ i) (h : i.toNat < xs.length) : pyGet xs i = .ok xs[i.toNat] := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have h' : k < xs.length := by simpa using h
  rw [pyGet_nat, List.getElem?_eq_getElem h']
  simp

theorem loop_next {α ρ : Type} (f : Unit → α → Res (Step Unit ρ)) (xs : List α) (h : ∀ x ∈ xs, f () x = .ok (.next ())) :
    loopStep f () xs = .ok (.inl ()) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [loopStep, h x (by simp)]
    exact ih fun y hy => h y (by simp [hy])

def oldStep {F : Type} [NL.Flt F] (E : Ext F) (input : List Int) (n : Int) (st : List Int × List Int) (x : Int) : Res (List Int × List Int) :=
  Shared.maybe_wrap_dim E x n true >>= fun d => pyGet input d >>= fun v => .ok (st.1 ++ [d], st.2 ++ [v])

def newStep {F : Type} [NL.Flt F] (E : Ext F) (input : List Int) (n : Int) (st : Bool × List Int × List Int) (x : Int) :
    Res (Bool × List Int × List Int) :=
  Shared.maybe_wrap_dim E x n true >>= fun d => pyGet input d >>= fun v =>
    .ok (decide (st.1 = true ∨ d ∈ st.2.1), st.2.1 ++ [d], st.2.2 ++ [v])

theorem old_len {F : Type} [NL.Flt F] (E : Ext F) (input : List Int) (n : Int) (xs : List Int) (s t : List Int × List Int)
    (h : List.foldlM (m := Res) (oldStep E input n) s xs = .ok t) : t.1.length = s.1.length + xs.length := by
  induction xs generalizing s with
  | nil => simp only [foldlM_nil, Except.ok.injEq] at h; subst h; simp
  | cons x xs ih =>
    rw [foldlM_cons] at h
    cases hw : oldStep E input n s x with
    | error e => rw [hw] at h; exact absurd h.symm (ok_ne_error _ _)
    | ok s' =>
      rw [hw, ok_bind] at h
      have h1 := ih s' h
      have h2 : s'.1.length = s.1.length + 1 := by
        unfold oldStep at hw
        cases ha : Shared.maybe_wrap_dim E x n true with
        | error e => rw [ha] at hw; exact absurd hw.symm (ok_ne_error _ _)
        | ok d =>
          rw [ha, ok_bind] at hw
          cases hb : pyGet input d with
          | error e => rw [hb] at hw; exact absurd hw.symm (ok_ne_error _ _)
          | ok v =>
            rw [hb, ok_bind] at hw
            simp only [Except.ok.injEq] at hw
            subst hw; simp
      simp only [List.length_cons]; omega

theorem step_rel {F : Type} [NL.Flt F] (E : Ext F) (input : List Int) (n : Int) (xs : List Int) :
    (∃ s' t', List.foldlM (m := Res) (newStep E input n) (false, [], []) xs = .ok s' ∧
        List.foldlM (m := Res) (oldStep E input n) ([], []) xs = .ok t' ∧ (s'.2 = t' ∧ (s'.1 = false → s'.2.1.Nodup))) ∨
    (∃ e, List.foldlM (m := Res) (newStep E input n) (false, [], []) xs = .error e ∧
        List.foldlM (m := Res) (oldStep E input n) ([], []) xs = .error e) := by
  apply foldlM_rel (fun (s : Bool × List Int × List Int) (t : List Int × List Int) => s.2 = t ∧ (s.1 = false → s.2.1.Nodup))
  · exact ⟨rfl, fun _ => List.nodup_nil⟩
  · rintro s t x _ ⟨h1, h2⟩
    subst h1
    unfold newStep oldStep
    cases Shared.maybe_wrap_dim E x n true with
    | error e => exact .inr ⟨e, rfl, rfl⟩
    | ok d =>
      simp only [ok_bind]
      cases pyGet input d with
      | error e => exact .inr ⟨e, rfl, rfl⟩
      | ok v =>
        refine .inl ⟨_, _, rfl, rfl, rfl, ?_⟩
        intro h
        have h' : ¬ (s.1 = true ∨ d ∈ s.2.1) := of_decide_eq_false h
        have h3 : s.1 = false := by
          cases hs : s.1 with
          | false => rfl
          | true => exact absurd (.inl hs) h'
        rw [List.nodup_append]
        refine ⟨h2 h3, by simp, ?_⟩
        intro a ha b hb e
        have hb' : b = d := by simpa using hb
        exact h' (.inr (hb' ▸ e ▸ ha))

theorem main : Prog.Statement := by
  intro F _ E input dims
  unfold New.permute Old.permute
  dsimp only
  by_cases h : ¬ (len input = len dims)
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    refine Eq.trans (bind_left _ (foldlM_congr (g := newStep E input (len dims)) dims (false, [], []) ?_)) ?_
    · intro s x _
      first
        | exact bind_left _ (wrap_step2 E x (len dims))
        | exact bind_left _ (wrap_step3 E x (len dims))
    refine Eq.trans ?_ (congrArg (fun r => r >>= _) (foldlM_range_list dims _ (oldStep E input (len dims)) ([], []) ?_)).symm
    · rcases step_rel E input (len dims) dims with ⟨s, t, hs, ht, h1, h2⟩ | ⟨e, hs, ht⟩
      · rw [ht]
        refine Eq.trans (congrArg (fun r => r >>= _) hs) ?_
        have hl := old_len E input (len dims) dims _ _ ht
        subst h1
        obtain ⟨rep, seen, ns⟩ := s
        simp only [ok_bind]
        cases rep with
        | true => simp only [if_true]
        | false =>
          have hn : seen.Nodup := h2 rfl
          have hl' : seen.length = dims.length := by simpa using hl
          simp only [Bool.false_eq_true, if_false]
          rw [loop_next]
          · rfl
          · intro i hi
            have hi' := range_mem hi
            simp only [len] at hi'
            rw [loop_next]
            · rfl
            · intro j hj
              have hj' := range_mem hj
              have li : i.toNat < seen.length := by omega
              have lj : j.toNat < seen.length := by omega
              have hne := List.pairwise_iff_getElem.mp hn j.toNat i.toNat lj li (by omega)
              rw [pyGet_in seen i (by omega) li, pyGet_in seen j (by omega) lj]
              simp only [ok_bind]
              rw [if_neg (fun e => hne e.symm)]
              rfl
      · rw [ht]
        exact congrArg (fun r => r >>= _) hs
    · intro s i x hx
      simp only [hx, ok_bind]
      rfl
