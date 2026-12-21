theorem range_sim {σ τ : Type} {f : σ → Int → Res σ} {g : τ → Int → Res τ} (φ : Int → σ → τ)
    (hstep : ∀ i s, g (φ i s) i = (f s i >>= fun s' => .ok (φ (i + 1) s'))) (k a : Nat) (s : σ) :
    List.foldlM (m := Res) g (φ (0 + (a : Int)) s) ((List.range' a k).map fun j : Nat => (0 : Int) + (j : Int)) =
    (List.foldlM (m := Res) f s ((List.range' a k).map fun j : Nat => (0 : Int) + (j : Int)) >>=
      fun s' => .ok (φ (0 + ((a + k : Nat) : Int)) s')) := by
  induction k generalizing a s with
  | zero => rfl
  | succ k ih =>
    rw [List.range'_succ, List.map_cons, foldlM_cons, foldlM_cons, hstep]
    cases f s (0 + (a : Int)) with
    | error e => rfl
    | ok s' =>
      have e1 : (0 : Int) + (a : Int) + 1 = 0 + ((a + 1 : Nat) : Int) := by omega
      have e2 : a + (k + 1) = a + 1 + k := by omega
      rw [ok_bind, ok_bind, ok_bind, e1, e2]
      exact ih (a + 1) s'

theorem inner {σ τ β : Type} {f : σ → Int → Res σ} {g : τ → Int → Res τ} (φ : Int → σ → τ)
    (hstep : ∀ i s, g (φ i s) i = (f s i >>= fun s' => .ok (φ (i + 1) s'))) (n : Int) (s : σ) (t : τ)
    (ht : t = φ 0 s) (k1 : τ → Res β) (k2 : σ → Res β) (hk : ∀ m s', k1 (φ m s') = k2 s') :
    (List.foldlM (m := Res) g t (pyRange 0 n) >>= k1) = (List.foldlM (m := Res) f s (pyRange 0 n) >>= k2) := by
  have h := range_sim φ hstep (n - 0).toNat 0 s
  subst ht
  unfold pyRange
  rw [List.range_eq_range']
  have e : φ 0 s = φ (0 + ((0 : Nat) : Int)) s := rfl
  rw [e, h]
  cases List.foldlM (m := Res) f s ((List.range' 0 (n - 0).toNat).map fun j : Nat => (0 : Int) + (j : Int)) with
  | error e => rfl
  | ok s' => exact hk _ _

theorem main : Prog.Statement := by
  intro F _ E encoded target
  simp only [New.route_pieces, Old.route_pieces, pure_eq_ok]
  refine bind_congr_right fun pts _ => ?_
  congr 1
  apply foldlM_congr
  intro s x _
  refine bind_congr_right fun u4 _ => ?_
  refine bind_congr_right fun u5 _ => ?_
  refine bind_congr_right fun u6 _ => ?_
  have hp : ∀ i : Int, NL.pyIntDiv (F := F) i (max 1 u6) = .ok (Flt.intDiv i (max 1 u6)) := by
    intro i
    unfold NL.pyIntDiv
    rw [if_neg (by omega)]
  simp only [hp, ok_bind]
  let pt : Int → F × F := fun i =>
    (Flt.add x.1.1 (Flt.mul (Flt.sub x.2.1 x.1.1) (Flt.intDiv i (max 1 u6))),
     Flt.add x.1.2 (Flt.mul (Flt.sub x.2.2 x.1.2) (Flt.intDiv i (max 1 u6))))
  refine inner (φ := fun i (s : List (Piece F) × Int) => (s.1, s.2, pt i,
    Flt.fmt "py:" (pt i).2 ++ (" " ++ Flt.fmt "py:" (pt i).1),
    Flt.fmt "py:.6f" (pt i).1 ++ ("," ++ Flt.fmt "py:.6f" (pt i).2))) ?_ _ _ _ rfl _ _ (fun _ _ => rfl)
  intro i s
  simp only [pt, bind_assoc]
  refine bind_congr_right fun u _ => ?_
  simp only [ok_bind, String.append_assoc]
