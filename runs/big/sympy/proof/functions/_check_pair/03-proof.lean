theorem run (m2 : List Int) {k1 : (Int × Int) ⊕ Int → Res Int} {k2 : Int ⊕ Int → Res Int}
    (hk : ∀ i x, k1 (.inl (i, x)) = k2 (.inl i)) (hr : ∀ r, k1 (.inr r) = k2 (.inr r)) (xs : List Int) (k : Nat) (idx : Int) :
    (loopStep (fun (st : Int × Int) (i : Int) => pyGet m2 st.2 >>= fun u =>
        if ¬(i = u) then (if ¬(st.1 = (-1 : Int)) then (.ok (.ret (-1 : Int)) : Res (Step (Int × Int) Int)) else .ok (.next (st.2, st.2 + (1 : Int))))
        else .ok (.next (st.1, st.2 + (1 : Int)))) (idx, (k : Int)) xs >>= k1) =
    (loopStep (fun (st : Int) (it : Int × Int) => pyGet m2 it.1 >>= fun u =>
        if ¬(it.2 = u) then (if st = (-1 : Int) then (.ok (.next it.1) : Res (Step Int Int)) else .ok (.ret (-1 : Int)))
        else .ok (.next st)) idx ((xs.zipIdx k).map (fun p => ((p.2 : Int), p.1))) >>= k2) := by
  induction xs generalizing k idx with
  | nil => simp only [List.zipIdx_nil, List.map_nil, loopStep, ok_bind, hk]
  | cons a xs ih =>
    have hc : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    have ih' := fun idx => ih (k + 1) idx
    simp only [hc] at ih'
    rw [List.zipIdx_cons, List.map_cons]
    unfold loopStep
    cases hg : pyGet m2 (k : Int) with
    | error e => simp only [hg, error_bind]
    | ok v =>
      by_cases h1 : a = v
      · simp only [hg, ok_bind, h1, not_true_eq_false, if_false, ih']
      · by_cases h2 : idx = -1
        · simp only [hg, ok_bind, h1, h2, not_true_eq_false, not_false_eq_true, if_true, if_false, ih']
        · simp only [hg, ok_bind, h1, h2, not_true_eq_false, not_false_eq_true, if_true, if_false, hr]

theorem main : Prog.Statement := by
  intro F _ E m1 m2
  unfold New._check_pair Old._check_pair pyEnum
  simp only [pure_eq_ok]
  exact run m2 (fun _ _ => rfl) (fun _ => rfl) m1 0 (-1)
