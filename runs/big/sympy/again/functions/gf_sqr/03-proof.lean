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

theorem fd2 (x : Int) : pyFloorDiv x 2 = .ok (x / 2) := by
  unfold pyFloorDiv
  rw [if_neg (by omega)]
  first
    | rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
    | rw [Int.fdiv_eq_ediv _ (by omega)]

theorem fm2 (x : Int) : Int.fmod x 2 = x % 2 := by
  first
    | exact Int.fmod_eq_emod_of_nonneg _ (by omega)
    | exact Int.fmod_eq_emod _ (by omega)

theorem sq (e : Int) : e ^ (Int.toNat (2 : Int)) = e * e := by
  have h : Int.toNat (2 : Int) = 2 := rfl
  rw [h, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

theorem body_eq (f h : List Int) (p i lo lo' hi hi' mid mid' : Int) (c c' : Prop) {d : Decidable c} {d' : Decidable c'}
    (h1 : lo = lo') (h2 : hi = hi') (h3 : c ↔ c') (h4 : c → mid = mid') :
    (List.foldlM (m := Res) (fun s j => pyGet f j >>= fun u => pyGet f (i - j) >>= fun v => .ok (s + u * v)) (0 : Int) (pyRange lo hi)
      >>= fun x => (if c then pyGet f mid >>= fun e => (.ok (x + x + e * e) : Res Int) else .ok (x + x))
      >>= fun y => pyMod y p >>= fun v => pyModify h i (fun _ => .ok v)) =
    (List.foldlM (m := Res) (fun s j => pyGet f j >>= fun u => pyGet f (i - j) >>= fun v => .ok (s + u * v)) (0 : Int) (pyRange lo' hi')
      >>= fun x => (if c' then pyGet f mid' >>= fun e => (.ok (x + x + e * e) : Res Int) else .ok (x + x))
      >>= fun y => pyMod y p >>= fun v => pyModify h i (fun _ => .ok v)) := by
  subst h1 h2
  refine bind_congr_right fun x _ => ?_
  refine bind_left _ ?_
  by_cases hc : c
  · rw [if_pos hc, if_pos (h3.mp hc), h4 hc]
  · rw [if_neg hc, if_neg (fun h => hc (h3.mpr h))]

theorem main : Prog.Statement := by
  intro F _ E f p K
  unfold New.gf_sqr Old.gf_sqr Old.gf_degree
  by_cases h0 : len f = 0
  · have : f = [] := len_eq_zero.mp h0
    subst this
    simp [pyRange, Shared.gf_strip]
  · have hpos : 0 < len f := by have := len_nonneg f; omega
    have hr : (2 : Int) * (len f - 1) + 1 = 2 * len f - 1 := by omega
    simp only [h0, not_true_eq_false, not_false_eq_true, if_false, pure_eq_ok, ok_bind, bind_ok_right, fd2, fm2, sq, hr]
    rw [range_split 0 (len f) (2 * len f - 1) (by omega) (by omega), foldlM_app, bassoc]
    refine bind_both ?_ ?_
    · refine foldlM_congr _ _ ?_
      intro h i hi
      have hr := mem_range hi
      refine body_eq _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
      · omega
      · omega
      · omega
      · intro _; omega
    · intro h1
      refine bind_left _ ?_
      refine foldlM_congr _ _ ?_
      intro h i hi
      have hr := mem_range hi
      refine body_eq _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
      · omega
      · omega
      · omega
      · intro _; omega
