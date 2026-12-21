theorem loop_aux {σ τ β : Type} {f : τ → Int → Res τ} {g : σ → Int → Res σ} (R : Int → σ → τ → Prop)
    {k2 : τ → Res β} {k1 : σ → Res β} (hk : ∀ i s t, R i s t → k2 t = k1 s)
    (step : ∀ i s t, R i s t → (∃ s' t', g s i = .ok s' ∧ f t (i + 1) = .ok t' ∧ R (i + 1) s' t') ∨
      (∃ e, g s i = .error e ∧ f t (i + 1) = .error e)) (n : Nat) :
    ∀ (a : Nat) (s : σ) (t : τ), R (a : Int) s t →
      (List.foldlM (m := Res) f t ((List.range' a n).map (fun k : Nat => (1 : Int) + (k : Int))) >>= k2) =
      (List.foldlM (m := Res) g s ((List.range' a n).map (fun k : Nat => (0 : Int) + (k : Int))) >>= k1) := by
  induction n with
  | zero => intro a s t h; exact hk _ _ _ h
  | succ n ih =>
    intro a s t h
    have e1 : (1 : Int) + (a : Int) = (a : Int) + 1 := by omega
    have e0 : (0 : Int) + (a : Int) = (a : Int) := by omega
    rw [List.range'_succ, List.map_cons, List.map_cons, foldlM_cons, foldlM_cons, e1, e0]
    rcases step _ s t h with ⟨s', t', hs, ht, hr⟩ | ⟨e, hs, ht⟩
    · rw [hs, ht]
      exact ih (a + 1) s' t' (by simpa using hr)
    · rw [hs, ht]; rfl

theorem loop {σ τ β : Type} {f : τ → Int → Res τ} {g : σ → Int → Res σ} (R : Int → σ → τ → Prop)
    {k2 : τ → Res β} {k1 : σ → Res β} (m : Int) (s : σ) (t : τ) (h0 : R 0 s t)
    (hk : ∀ i s t, R i s t → k2 t = k1 s)
    (step : ∀ i s t, R i s t → (∃ s' t', g s i = .ok s' ∧ f t (i + 1) = .ok t' ∧ R (i + 1) s' t') ∨
      (∃ e, g s i = .error e ∧ f t (i + 1) = .error e)) :
    (List.foldlM (m := Res) f t (pyRange 1 (m + 1)) >>= k2) = (List.foldlM (m := Res) g s (pyRange 0 m) >>= k1) := by
  have e1 : (m + 1 - 1).toNat = m.toNat := by omega
  have e0 : (m - 0).toNat = m.toNat := by omega
  unfold pyRange
  rw [e1, e0, List.range_eq_range']
  exact loop_aux R hk step m.toNat 0 s t h0

def pt {F : Type} [Flt F] (m : Int) (a b : F × F) (i : Int) : F × F :=
  (Flt.add a.1 (Flt.mul (Flt.sub b.1 a.1) (Flt.intDiv i m)), Flt.add a.2 (Flt.mul (Flt.sub b.2 a.2) (Flt.intDiv i m)))

theorem max_eq (u : Int) : (if u < 1 then (1 : Int) else u) = max 1 u := by
  split <;> omega

theorem main : Prog.Statement := by
  intro F _ E encoded target
  unfold New.route_pieces Old.route_pieces
  apply bind_congr_right
  intro points _
  have key : ∀ (A B : Res (List (Piece F) × Int)) (k : List (Piece F) × Int → Res (List (Piece F))), A = B → (A >>= k) = (B >>= k) := by
    intro A B k h; rw [h]
  apply key
  apply foldlM_congr
  intro st seg _
  simp only [Old.distance_meters, bind_assoc, ok_bind, pure_eq_ok, max_eq]
  apply bind_congr_right; intro u1 _
  apply bind_congr_right; intro u2 _
  apply bind_congr_right; intro u3 _
  apply bind_congr_right; intro u4 _
  have hpos : max 1 u4 ≠ 0 := by omega
  generalize max 1 u4 = m at hpos ⊢
  have hd : ∀ i : Int, (pyIntDiv i m : Res F) = .ok (Flt.intDiv i m) := by
    intro i; simp [pyIntDiv, hpos]
  simp only [hd, ok_bind]
  obtain ⟨a, b⟩ := seg
  refine loop (fun i s t => t.2.2.2 = (s.1, s.2, pt m a b i,
      Flt.fmt "py:" (pt m a b i).2 ++ (" " ++ Flt.fmt "py:" (pt m a b i).1),
      Flt.fmt "py:.6f" (pt m a b i).1 ++ ("," ++ Flt.fmt "py:.6f" (pt m a b i).2))) m _ _ rfl ?_ ?_
  · intro i s t h
    simp only [h]
  · rintro i ⟨p, o⟩ ⟨r, la, lo, p', o', fi, fw, fk⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    simp only [pt]
    generalize E.polyline_encode _ = e
    cases e with
    | error e => exact .inr ⟨e, rfl, rfl⟩
    | ok e =>
      refine .inl ⟨_, _, rfl, rfl, ?_⟩
      simp [String.append_assoc]
