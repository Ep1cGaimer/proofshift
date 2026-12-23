theorem res_bind_assoc {α β γ : Type} (x : Res α)
    (f : α → Res β) (g : β → Res γ) :
    ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := by
  cases x <;> rfl

theorem fold_append {α σ : Type} (f : σ → α → Res σ)
    (xs ys : List α) (s : σ) :
    List.foldlM f s (xs ++ ys) =
      (List.foldlM f s xs >>= fun t => List.foldlM f t ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, foldlM_cons, foldlM_cons]
    cases f s x with
    | error e => rfl
    | ok t => exact ih t

theorem cached_range {σ τ : Type}
    (f : σ → Int → Res σ) (g : τ → Int → Res τ)
    (lift : Nat → σ → τ)
    (step : ∀ i s,
      g (lift i s) (i : Int) =
        (f s (i : Int) >>= fun t => .ok (lift (i + 1) t)))
    (n : Nat) (s : σ) :
    List.foldlM g (lift 0 s)
        ((List.range n).map (fun i : Nat => (i : Int))) =
      (List.foldlM f s
          ((List.range n).map (fun i : Nat => (i : Int))) >>=
        fun t => .ok (lift n t)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_cons,
      List.map_nil, fold_append]
    rw [ih]
    cases List.foldlM f s
        ((List.range n).map (fun i : Nat => (i : Int))) with
    | error e => rfl
    | ok t =>
      simp only [ok_bind, foldlM_cons, foldlM_nil, bind_ok_right]
      exact step n t

theorem cached_finish {σ τ β : Type}
    {f : σ → Int → Res σ} {g : τ → Int → Res τ}
    {lift : Nat → σ → τ} {n : Nat} {s : σ}
    {finish : τ → Res β} {oldFinish : σ → Res β}
    (step : ∀ i t,
      g (lift i t) (i : Int) =
        (f t (i : Int) >>= fun u => .ok (lift (i + 1) u)))
    (done : ∀ t, finish (lift n t) = oldFinish t) :
    (List.foldlM g (lift 0 s)
        ((List.range n).map (fun i : Nat => (i : Int))) >>= finish) =
      (List.foldlM f s
        ((List.range n).map (fun i : Nat => (i : Int))) >>= oldFinish) := by
  rw [cached_range f g lift step n s]
  cases List.foldlM f s
      ((List.range n).map (fun i : Nat => (i : Int))) with
  | error e => rfl
  | ok t => exact done t

theorem main : Prog.Statement := by
  intro F inst E encoded target_meters
  unfold New.route_pieces Old.route_pieces
  apply bind_congr_right
  intro points _
  try dsimp only
  apply congrArg (fun r : Res (List (Piece F) × Int) =>
    r >>= fun st => (pure st.1 : Res (List (Piece F))))
  apply foldlM_congr
  intro s edge _
  try dsimp only
  apply bind_congr_right
  intro distance _
  apply bind_congr_right
  intro quotient _
  apply bind_congr_right
  intro ceiling _
  have hn : max (1 : Int) ceiling ≠ 0 := by omega
  simp only [pyIntDiv, if_neg hn, ok_bind]
  simp only [pyRange, Int.sub_zero, Int.zero_add]
  let lift (i : Nat) (s : List (Piece F) × Int) :
      F × List (Piece F) × Int × (F × F) :=
    (Flt.intDiv (i : Int) (max (1 : Int) ceiling),
      s.1, s.2,
      (Flt.add edge.1.1
          (Flt.mul (Flt.sub edge.2.1 edge.1.1)
            (Flt.intDiv (i : Int) (max (1 : Int) ceiling))),
       Flt.add edge.1.2
          (Flt.mul (Flt.sub edge.2.2 edge.1.2)
            (Flt.intDiv (i : Int) (max (1 : Int) ceiling)))))
  refine cached_finish (lift := lift) ?_ ?_
  · intro i t
    have hi : ((i + 1 : Nat) : Int) = (i : Int) + 1 := by omega
    dsimp [lift]
    simp only [hi, res_bind_assoc]
    apply bind_congr_right
    intro encodedPiece _
    rfl
  · intro t
    rfl
