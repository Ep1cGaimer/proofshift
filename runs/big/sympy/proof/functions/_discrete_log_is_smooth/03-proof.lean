theorem pyGet_lt {α : Type} (xs : List α) (k : Nat) (h : k < xs.length) : pyGet xs (k : Int) = .ok xs[k] := by
  have h1 : (0 : Int) ≤ (k : Int) := by omega
  have h2 : (k : Int) < (xs.length : Int) := by omega
  simp [pyGet, pyPos, h]

theorem incr_ok (xs : List Int) (i : Int) (h0 : 0 ≤ i) (h : i < xs.length) :
    ∃ ys, pyModify xs i (fun _ => pyGet xs i >>= fun u => .ok (u + 1)) = .ok ys ∧ ys.length = xs.length := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hk : k < xs.length := by omega
  refine ⟨xs.set k (xs[k] + 1), ?_, by simp⟩
  rw [pyGet_lt xs k hk]
  simp [pyModify, pyPos, hk]

def stepO (i p : Int) : (List Int × Int) → Res (Step (List Int × Int) Empty) := fun s =>
  pyMod s.2 p >>= fun r =>
    if r = 0 then
      pyModify s.1 i (fun _ => pyGet s.1 i >>= fun u => .ok (u + 1)) >>= fun x =>
        pyFloorDiv s.2 p >>= fun y => .ok (.next (x, y))
    else .ok (.stop (s.1, s.2))

def bodyO (s : List Int × Int) (it : Int × Int) : Res (List Int × Int) :=
  whileStep (stepO it.1 it.2) (s.1, s.2) >>= fun r =>
    match r with
    | .inl t => .ok (t.1, t.2)
    | .inr r => nomatch r

def stepN (p : Int) : Int → Res (Step Int Empty) := fun m =>
  pyMod m p >>= fun r => if r = 0 then pyFloorDiv m p >>= fun y => .ok (.next y) else .ok (.stop m)

def bodyN (m : Int) (p : Int) : Res Int :=
  whileStep (stepN p) m >>= fun r =>
    match r with
    | .inl t => .ok t
    | .inr r => nomatch r

theorem mod_ok (n p : Int) (h : ¬ p = 0) : pyMod n p = .ok (Int.fmod n p) := by simp [pyMod, h]
theorem div_ok (n p : Int) (h : ¬ p = 0) : pyFloorDiv n p = .ok (Int.fdiv n p) := by simp [pyFloorDiv, h]

theorem item (L : Nat) (i p : Int) (h0 : 0 ≤ i) (h : i < L) (s : List Int × Int) (t : Int)
    (hR : s.1.length = L ∧ s.2 = t) :
    (∃ s' t', bodyO s (i, p) = .ok s' ∧ bodyN t p = .ok t' ∧ (s'.1.length = L ∧ s'.2 = t')) ∨
    (∃ e, bodyO s (i, p) = .error e ∧ bodyN t p = .error e) := by
  have key := whileStep_rel (f := stepO i p) (g := stepN p)
    (fun s t => s.1.length = L ∧ s.2 = t) (fun s t => s.1.length = L ∧ s.2 = t) (s.1, s.2) t hR (by
      intro s t hst
      obtain ⟨hl, ht⟩ := hst
      subst ht
      unfold stepO stepN
      by_cases hp : p = 0
      · have e : pyMod s.2 p = .error .zeroDiv := by simp [pyMod, hp]
        rw [e]
        exact Match.error
      · rw [mod_ok _ _ hp, div_ok _ _ hp]
        simp only [ok_bind]
        by_cases hr : Int.fmod s.2 p = 0
        · obtain ⟨ys, hy, hl'⟩ := incr_ok s.1 i h0 (by omega)
          simp only [if_pos hr, hy, ok_bind]
          exact Match.next ⟨hl'.trans hl, rfl⟩
        · simp only [if_neg hr]
          exact Match.stop ⟨hl, rfl⟩)
  rcases key with ⟨s', t', hs, ht, hq⟩ | ⟨r, _, _⟩ | ⟨e, hs, ht⟩
  · refine .inl ⟨s', t', ?_, ?_, hq⟩
    · show (whileStep (stepO i p) (s.1, s.2) >>= _) = _
      rw [hs]; rfl
    · unfold bodyN
      rw [ht]; rfl
  · exact nomatch r
  · refine .inr ⟨e, ?_, ?_⟩
    · show (whileStep (stepO i p) (s.1, s.2) >>= _) = _
      rw [hs]; rfl
    · unfold bodyN
      rw [ht]; rfl

theorem enum_snd (fb : List Int) : (pyEnum fb).map (fun it => it.2) = fb := by
  apply List.ext_getElem
  · simp [pyEnum]
  · intro i h1 h2
    simp [pyEnum]

theorem foldlM_map' {α β σ : Type} (g : σ → β → Res σ) (f : α → β) (xs : List α) (s : σ) :
    List.foldlM (m := Res) g s (xs.map f) = List.foldlM (m := Res) (fun s x => g s (f x)) s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, foldlM_cons, foldlM_cons]
    exact bind_congr_right fun a _ => ih a

theorem rel (fb : List Int) (n : Int) (fs : List Int) (hf : fs.length = fb.length) :
    (∃ s m, List.foldlM (m := Res) bodyO (fs, n) (pyEnum fb) = .ok s ∧ List.foldlM (m := Res) bodyN n fb = .ok m ∧ s.2 = m) ∨
    (∃ e, List.foldlM (m := Res) bodyO (fs, n) (pyEnum fb) = .error e ∧ List.foldlM (m := Res) bodyN n fb = .error e) := by
  have e : List.foldlM (m := Res) bodyN n fb = List.foldlM (m := Res) (fun t (it : Int × Int) => bodyN t it.2) n (pyEnum fb) := by
    rw [← foldlM_map', enum_snd]
  rw [e]
  rcases foldlM_rel (f := bodyO) (g := fun t (it : Int × Int) => bodyN t it.2)
    (fun (s : List Int × Int) (t : Int) => s.1.length = fb.length ∧ s.2 = t) (pyEnum fb) (fs, n) n ⟨hf, rfl⟩ (by
      intro s t x hx hR
      obtain ⟨k, hk, hxk⟩ := List.getElem_of_mem hx
      have h1 : x.1 = (k : Int) := by rw [← hxk]; simp [pyEnum]
      have h2 : k < fb.length := by simpa [pyEnum] using hk
      exact item fb.length x.1 x.2 (by omega) (by omega) s t hR) with ⟨s, t, hs, ht, hq⟩ | ⟨e, hs, ht⟩
  · exact .inl ⟨s, t, hs, ht, hq.2⟩
  · exact .inr ⟨e, hs, ht⟩

theorem fdiv_dvd (s p : Int) (h : Int.fmod s p = 0) : s = p * Int.fdiv s p := by
  have := Int.fmod_def s p
  omega

theorem body_dvd (m p m' : Int) (h : bodyN m p = .ok m') : m' ∣ m := by
  have key := whileStep_rel (f := stepN p) (g := stepN p)
    (fun s t => s = t ∧ s ∣ m) (fun s t => s = t ∧ s ∣ m) m m ⟨rfl, Int.dvd_refl m⟩ (by
      intro s t hst
      obtain ⟨ht, hd⟩ := hst
      subst ht
      unfold stepN
      by_cases hp : p = 0
      · have e : pyMod s p = .error .zeroDiv := by simp [pyMod, hp]
        rw [e]
        exact Match.error
      · rw [mod_ok _ _ hp, div_ok _ _ hp]
        simp only [ok_bind]
        by_cases hr : Int.fmod s p = 0
        · simp only [if_pos hr]
          refine Match.next ⟨rfl, Int.dvd_trans ⟨p, ?_⟩ hd⟩
          rw [Int.mul_comm]
          exact fdiv_dvd s p hr
        · simp only [if_neg hr]
          exact Match.stop ⟨rfl, hd⟩)
  unfold bodyN at h
  rcases key with ⟨s', t', hs, ht, hq⟩ | ⟨r, _, _⟩ | ⟨e, hs, ht⟩
  · rw [hs] at h
    have h' : s' = m' := by injection h
    rw [← h']; exact hq.2
  · exact nomatch r
  · rw [hs] at h
    exact nomatch h

theorem body_skip (n m p : Int) (hp : ¬ p = 0) (hn : ¬ Int.fmod n p = 0) (hd : m ∣ n) : bodyN m p = .ok m := by
  have hm : ¬ Int.fmod m p = 0 := by
    intro h
    apply hn
    have h1 := fdiv_dvd m p h
    obtain ⟨k, hk⟩ := hd
    rw [hk, h1, Int.mul_assoc]
    exact Int.mul_fmod_right _ _
  unfold bodyN
  rw [whileStep_unfold]
  have : stepN p m = .ok (.stop m) := by
    unfold stepN
    rw [mod_ok _ _ hp]
    simp only [ok_bind, if_neg hm]
  rw [this]
  rfl

theorem fold_filter (n : Int) (fb : List Int) (h0 : ¬ (0 : Int) ∈ fb) : ∀ m, m ∣ n →
    List.foldlM (m := Res) bodyN m fb =
      List.foldlM (m := Res) bodyN m (fb.filter fun p => decide (¬ ¬ (Int.fmod n p = 0))) := by
  induction fb with
  | nil => intro m _; rfl
  | cons p fb ih =>
    intro m hd
    have hp : ¬ p = 0 := fun h => h0 (by simp [h])
    have h0' : ¬ (0 : Int) ∈ fb := fun h => h0 (by simp [h])
    by_cases h : Int.fmod n p = 0
    · rw [List.filter_cons_of_pos (by simp [h]), foldlM_cons, foldlM_cons]
      exact bind_congr_right fun a ha => ih h0' a (Int.dvd_trans (body_dvd m p a ha) hd)
    · rw [List.filter_cons_of_neg (by simp [h]), foldlM_cons, body_skip n m p hp h hd, ok_bind]
      exact ih h0' m hd

theorem filterR_ok (n : Int) (fb : List Int) (h0 : ¬ (0 : Int) ∈ fb) :
    filterR (fun p => pyMod n p >>= fun r => .ok (decide (¬ ¬ (r = 0)))) fb =
      .ok (fb.filter fun p => decide (¬ ¬ (Int.fmod n p = 0))) := by
  induction fb with
  | nil => rfl
  | cons p fb ih =>
    have hp : ¬ p = 0 := fun h => h0 (by simp [h])
    have h0' : ¬ (0 : Int) ∈ fb := fun h => h0 (by simp [h])
    unfold filterR
    rw [ih h0', mod_ok _ _ hp]
    simp only [ok_bind, pure_eq_ok, List.filter_cons]

theorem old_eq {F : Type} [Flt F] (E : Ext F) (n : Int) (fb : List Int) :
    Old._discrete_log_is_smooth E n fb =
      (List.foldlM (m := Res) bodyO (List.replicate (Int.toNat (len fb)) 0, n) (pyEnum fb) >>= fun s =>
        if ¬ (s.2 = 1) then .ok none else .ok (some s.1)) := rfl

theorem exp_eq {F : Type} [Flt F] (E : Ext F) (n : Int) (fb : List Int) :
    New._discrete_log_exponents_for0 E n fb = Old._discrete_log_is_smooth E n fb := rfl

theorem new_eq {F : Type} [Flt F] (E : Ext F) (n : Int) (fb : List Int) :
    New._discrete_log_is_smooth E n fb =
      if (0 : Int) ∈ fb then (New._discrete_log_exponents_for0 E n fb >>= fun u => .ok u)
      else (filterR (fun p => pyMod n p >>= fun r => .ok (decide (¬ ¬ (r = 0)))) fb >>= fun u =>
        List.foldlM (m := Res) bodyN n (u.map fun p => p) >>= fun m =>
          if ¬ (m = 1) then .ok none else (New._discrete_log_exponents_for0 E n fb >>= fun u => .ok u)) := rfl

theorem main : Prog.Statement := by
  intro F _ E n fb
  rw [new_eq]
  simp only [bind_ok_right, exp_eq]
  by_cases h0 : (0 : Int) ∈ fb
  · rw [if_pos h0]
  · rw [if_neg h0, filterR_ok n fb h0, ok_bind, List.map_id', ← fold_filter n fb h0 n (Int.dvd_refl n)]
    rcases rel fb n (List.replicate (Int.toNat (len fb)) 0) (by simp [len]) with ⟨s, m, hs, hm, h⟩ | ⟨e, hs, hm⟩
    · rw [hm, ok_bind]
      by_cases h1 : m = 1
      · rw [if_neg (not_not_intro h1)]
      · rw [if_pos h1, old_eq, hs, ok_bind, h, if_pos h1]
    · rw [hm, old_eq, hs]; rfl
