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
  | error e => exact absurd h (by simp)
  | ok a => exact ⟨a, rfl, h⟩

theorem bind_left {α β : Type} {x y : Res α} (f : α → Res β) (h : x = y) : (x >>= f) = (y >>= f) := by rw [h]

theorem bind_both {α β : Type} {x y : Res α} {f g : α → Res β} (h : x = y) (h' : ∀ a, f a = g a) : (x >>= f) = (y >>= g) := by
  rw [h, funext h']

theorem bassoc {α β γ : Type} (x : Res α) (f : α → Res β) (g : β → Res γ) :
    ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := by cases x <;> rfl

theorem mem_range {i a b : Int} (h : i ∈ pyRange a b) : a ≤ i ∧ i < b := by
  simp only [pyRange, List.mem_map, List.mem_range] at h
  obtain ⟨k, hk, rfl⟩ := h
  omega

theorem range_shift (a b d : Int) : pyRange (a + d) (b + d) = (pyRange a b).map (fun x => x + d) := by
  unfold pyRange
  rw [show b + d - (a + d) = b - a by omega, List.map_map]
  apply List.map_congr_left
  intro k _
  simp only [Function.comp]; omega

theorem range_split (a m b : Int) (h1 : a ≤ m) (h2 : m ≤ b) : pyRange a b = pyRange a m ++ pyRange m b := by
  unfold pyRange
  rw [show (b - a).toNat = (m - a).toNat + (b - m).toNat by omega, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp]; omega

theorem foldlM_map' {α β σ : Type} (g : α → β) (f : σ → β → Res σ) (xs : List α) (s : σ) :
    List.foldlM (m := Res) f s (xs.map g) = List.foldlM (m := Res) (fun s x => f s (g x)) s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, foldlM_cons, foldlM_cons]
    exact bind_congr_right fun a _ => ih a

theorem foldlM_app {α σ : Type} (f : σ → α → Res σ) (xs ys : List α) (s : σ) :
    List.foldlM (m := Res) f s (xs ++ ys) = (List.foldlM (m := Res) f s xs >>= fun s => List.foldlM (m := Res) f s ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, foldlM_cons, foldlM_cons, bassoc]
    exact bind_congr_right fun a _ => ih a

theorem fold_shift {σ : Type} {f g : σ → Int → Res σ} (c : σ) (d lo hi lo' hi' : Int) (h1 : lo' = lo + d) (h2 : hi' = hi + d)
    (h : ∀ s j, f s (j + d) = g s j) :
    List.foldlM (m := Res) f c (pyRange lo' hi') = List.foldlM (m := Res) g c (pyRange lo hi) := by
  rw [h1, h2, range_shift, foldlM_map']
  exact foldlM_congr _ _ fun s x _ => h s x

theorem main : Prog.Statement := by
  intro F _ E f g p K
  unfold New.gf_quo Old.gf_quo Old.gf_degree
  cases g with
  | nil => simp only [len_nil, not_true_eq_false, not_false_eq_true, if_true, error_bind]
  | cons b g =>
    simp only [lne, get0, not_true_eq_false, not_false_eq_true, if_false, pure_eq_ok, ok_bind, bind_ok_right, error_bind]
    by_cases hd : len f - 1 < len (b :: g) - 1
    · simp only [hd, if_true]
    · simp only [hd, if_false]
      refine bind_congr_right fun inv _ => ?_
      refine bind_left _ ?_
      refine foldlM_congr _ _ ?_
      intro h i hi
      have hr := mem_range hi
      refine bind_congr_right fun c _ => ?_
      refine bind_left _ ?_
      have e1 : ∀ j : Int, j + (i - (len (b :: g) - 1)) = i + j - (len (b :: g) - 1) := by intro j; omega
      have e2 : ∀ j : Int, i - (j + (i - (len (b :: g) - 1))) = len (b :: g) - 1 - j := by intro j; omega
      by_cases hc : i < len (b :: g) - 1
      · simp only [hc, if_true]
        refine fold_shift c (i - (len (b :: g) - 1)) _ _ _ _ (by omega) (by omega) ?_
        intro s j
        try dsimp only
        rw [e2, e1]
      · simp only [hc, if_false]
        refine fold_shift c (i - (len (b :: g) - 1)) _ _ _ _ (by omega) (by omega) ?_
        intro s j
        try dsimp only
        rw [e2, e1]
