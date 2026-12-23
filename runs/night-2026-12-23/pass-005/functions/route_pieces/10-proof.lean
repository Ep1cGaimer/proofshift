theorem res_bind_assoc {α β γ : Type}
    (x : NL.Res α) (f : α → NL.Res β) (g : β → NL.Res γ) :
    ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := by
  cases x <;> rfl

theorem bind_fold_congr
    {α σ β : Type}
    {f g : σ → α → NL.Res σ}
    (xs : List α) (s : σ) (k : σ → NL.Res β)
    (h : ∀ s, ∀ x ∈ xs, f s x = g s x) :
    (List.foldlM (m := NL.Res) f s xs >>= k) =
      (List.foldlM (m := NL.Res) g s xs >>= k) := by
  rw [NL.foldlM_congr xs s h]

theorem fold_cache
    {α σ τ β : Type}
    (lift : σ → τ)
    (f : σ → α → NL.Res σ)
    (g : τ → α → NL.Res τ)
    (k : τ → NL.Res β)
    (l : σ → NL.Res β)
    (step : ∀ s x, g (lift s) x =
      (f s x >>= fun s' => pure (lift s')))
    (finish : ∀ s, k (lift s) = l s)
    (xs : List α) (s : σ) :
    (List.foldlM (m := NL.Res) g (lift s) xs >>= k) =
      (List.foldlM (m := NL.Res) f s xs >>= l) := by
  induction xs generalizing s with
  | nil =>
      simpa only [NL.foldlM_nil, NL.ok_bind] using finish s
  | cons x xs ih =>
      rw [NL.foldlM_cons, NL.foldlM_cons, step]
      cases h : f s x with
      | error e =>
          simp only [NL.error_bind]
      | ok s' =>
          simp only [NL.ok_bind, NL.pure_eq_ok]
          exact ih s'

theorem main : Prog.Statement := by
  intro F _ E encoded target_meters
  unfold New.route_pieces Old.route_pieces
  apply NL.bind_congr_right
  intro points _
  try dsimp only
  apply bind_fold_congr
  intro state edge _
  try dsimp only
  apply NL.bind_congr_right
  intro distance _
  apply NL.bind_congr_right
  intro quotient _
  apply NL.bind_congr_right
  intro ceiling _
  try dsimp only
  apply NL.bind_congr_right
  intro initial_ratio _
  try dsimp only
  apply fold_cache
    (lift := fun s : F × List (Piece F) × Int × (F × F) =>
      (s.1, s.2.1, s.2.2.1, s.2.2.2,
        NL.Flt.fmt "py:.6f" s.2.2.2.1 ++
          ("," ++ NL.Flt.fmt "py:.6f" s.2.2.2.2)))
    (s := (initial_ratio, state.1, state.2,
      (NL.Flt.add edge.1.1
          (NL.Flt.mul (NL.Flt.sub edge.2.1 edge.1.1) initial_ratio),
       NL.Flt.add edge.1.2
          (NL.Flt.mul (NL.Flt.sub edge.2.2 edge.1.2) initial_ratio))))
  · intro s index
    try dsimp only
    try simp only [res_bind_assoc]
    apply NL.bind_congr_right
    intro ratio _
    try simp only [res_bind_assoc]
    apply NL.bind_congr_right
    intro encoded_piece _
    rfl
  · intro s
    rfl
