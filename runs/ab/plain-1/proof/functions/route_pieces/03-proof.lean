def Same {σ τ : Type} (R : σ → τ → Prop) : NL.Res σ → NL.Res τ → Prop
  | .ok s, .ok t => R s t
  | .error e, .error e' => e = e'
  | _, _ => False

theorem range_snoc {σ : Type} (f : σ → Int → NL.Res σ) (s : σ) (m : Nat) :
    List.foldlM (m := NL.Res) f s ((List.range (m + 1)).map (fun k : Nat => (0 : Int) + (k : Int)))
      = (List.foldlM (m := NL.Res) f s ((List.range m).map (fun k : Nat => (0 : Int) + (k : Int))) >>= fun s' => f s' ((0 : Int) + (m : Int))) := by
  rw [List.range_succ, List.map_append, List.foldlM_append]
  simp only [List.map_cons, List.map_nil, foldlM_cons, foldlM_nil, bind_ok_right]

theorem range_same {σ τ : Type} {f : σ → Int → NL.Res σ} {g : τ → Int → NL.Res τ} (R : Nat → σ → τ → Prop) (s : σ) (t : τ)
    (h0 : R 0 s t)
    (step : ∀ (i : Nat) s t, R i s t → Same (R (i + 1)) (f s ((0 : Int) + (i : Int))) (g t ((0 : Int) + (i : Int)))) (m : Nat) :
    Same (R m) (List.foldlM (m := NL.Res) f s ((List.range m).map (fun k : Nat => (0 : Int) + (k : Int))))
      (List.foldlM (m := NL.Res) g t ((List.range m).map (fun k : Nat => (0 : Int) + (k : Int)))) := by
  induction m with
  | zero => exact h0
  | succ m ih =>
    rw [range_snoc, range_snoc]
    generalize List.foldlM (m := NL.Res) f s ((List.range m).map (fun k : Nat => (0 : Int) + (k : Int))) = A at ih ⊢
    generalize List.foldlM (m := NL.Res) g t ((List.range m).map (fun k : Nat => (0 : Int) + (k : Int))) = B at ih ⊢
    cases A with
    | error e =>
      cases B with
      | error e' => exact ih
      | ok b => exact ih.elim
    | ok a =>
      cases B with
      | error e' => exact ih.elim
      | ok b => exact step m a b ih

theorem range_fin {σ τ ρ : Type} {f : σ → Int → NL.Res σ} {g : τ → Int → NL.Res τ} (R : Nat → σ → τ → Prop) (n : Int) (s : σ) (t : τ)
    (p : σ → NL.Res ρ) (q : τ → NL.Res ρ) (h0 : R 0 s t)
    (step : ∀ (i : Nat) s t, R i s t → Same (R (i + 1)) (f s ((0 : Int) + (i : Int))) (g t ((0 : Int) + (i : Int))))
    (hout : ∀ i s t, R i s t → p s = q t) :
    (List.foldlM (m := NL.Res) f s (NL.pyRange 0 n) >>= p) = (List.foldlM (m := NL.Res) g t (NL.pyRange 0 n) >>= q) := by
  have h := range_same R s t h0 step (n - 0).toNat
  unfold NL.pyRange
  generalize List.foldlM (m := NL.Res) f s ((List.range (n - 0).toNat).map (fun k : Nat => (0 : Int) + (k : Int))) = A at h ⊢
  generalize List.foldlM (m := NL.Res) g t ((List.range (n - 0).toNat).map (fun k : Nat => (0 : Int) + (k : Int))) = B at h ⊢
  cases A with
  | error e =>
    cases B with
    | error e' => exact congrArg Except.error h
    | ok b => exact h.elim
  | ok a =>
    cases B with
    | error e' => exact h.elim
    | ok b => exact hout _ a b h

theorem main : Prog.Statement := by
  intro F _ E encoded target
  unfold New.route_pieces Old.route_pieces
  refine bind_congr_right fun pts _ => ?_
  dsimp only
  congr 1
  apply foldlM_congr
  rintro ⟨pieces, ord⟩ ⟨⟨a, b⟩, ⟨c, d⟩⟩ _
  dsimp only
  refine bind_congr_right fun dist _ => ?_
  refine bind_congr_right fun quot _ => ?_
  refine bind_congr_right fun u _ => ?_
  generalize hmax : max (1 : Int) u = n
  have hn : n ≠ 0 := by omega
  have idiv : ∀ j : Int, (NL.pyIntDiv j n : NL.Res F) = .ok (NL.Flt.intDiv j n) := by
    intro j; simp [NL.pyIntDiv, hn]
  simp only [idiv, ok_bind, pure_eq_ok]
  refine range_fin (fun (i : Nat) (s : F × F × F × (F × F) × String × String × List (Piece F) × Int) (t : List (Piece F) × Int) =>
      s.2.2.2.1 = (NL.Flt.add a (NL.Flt.mul (NL.Flt.sub c a) (NL.Flt.intDiv ((0 : Int) + (i : Int)) n)),
                   NL.Flt.add b (NL.Flt.mul (NL.Flt.sub d b) (NL.Flt.intDiv ((0 : Int) + (i : Int)) n))) ∧
      s.2.2.2.2.1 = (NL.Flt.fmt "py:" (NL.Flt.add b (NL.Flt.mul (NL.Flt.sub d b) (NL.Flt.intDiv ((0 : Int) + (i : Int)) n)))) ++
          (" " ++ (NL.Flt.fmt "py:" (NL.Flt.add a (NL.Flt.mul (NL.Flt.sub c a) (NL.Flt.intDiv ((0 : Int) + (i : Int)) n))))) ∧
      s.2.2.2.2.2.1 = (NL.Flt.fmt "py:.6f" (NL.Flt.add a (NL.Flt.mul (NL.Flt.sub c a) (NL.Flt.intDiv ((0 : Int) + (i : Int)) n)))) ++
          ("," ++ (NL.Flt.fmt "py:.6f" (NL.Flt.add b (NL.Flt.mul (NL.Flt.sub d b) (NL.Flt.intDiv ((0 : Int) + (i : Int)) n))))) ∧
      s.2.2.2.2.2.2.1 = t.1 ∧ s.2.2.2.2.2.2.2 = t.2)
    n _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩ ?_ ?_
  · rintro i ⟨r, la, lo, se, w, k, ps, o⟩ ⟨ps', o'⟩ ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    subst h1 h2 h3 h4 h5
    have hi : (0 : Int) + ((i + 1 : Nat) : Int) = (0 : Int) + (i : Int) + 1 := by omega
    dsimp only
    rw [hi]
    generalize E.polyline_encode _ = enc
    cases enc with
    | error e => rfl
    | ok v => exact ⟨rfl, rfl, rfl, by simp only [String.append_assoc], rfl⟩
  · rintro i ⟨r, la, lo, se, w, k, ps, o⟩ ⟨ps', o'⟩ ⟨_, _, _, h4, h5⟩
    dsimp only at h4 h5
    subst h4 h5
    rfl
