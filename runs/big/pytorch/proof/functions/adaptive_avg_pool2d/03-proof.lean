theorem pyPos_nat {n k : Nat} (h : k < n) : pyPos n (k : Int) = some k := by
  have a : (0 : Int) ≤ (k : Int) := by omega
  have b : (k : Int) < (n : Int) := by omega
  unfold pyPos
  simp only [if_pos a, if_pos b, Int.toNat_natCast]

theorem lt_of_get {α : Type} {xs : List α} {k : Nat} {x : α} (h : xs[k]? = some x) : k < xs.length := by
  rcases Nat.lt_or_ge k xs.length with h1 | h1
  · exact h1
  · rw [List.getElem?_eq_none h1] at h; cases h

theorem pyGet_nat {α : Type} {xs : List α} {k : Nat} {x : α} (h : xs[k]? = some x) : pyGet xs (k : Int) = .ok x := by
  unfold pyGet
  rw [pyPos_nat (lt_of_get h)]
  simp only [h]

theorem pyGet_in {α : Type} (xs : List α) (i : Int) (h0 : 0 ≤ i) (h1 : i < len xs) : ∃ x, pyGet xs i = .ok x := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hk : k < xs.length := by unfold len at h1; omega
  exact ⟨xs[k], pyGet_nat (List.getElem?_eq_getElem hk)⟩

theorem pyPos_neg (n : Nat) (d : Int) (h0 : -(n : Int) ≤ d) (h1 : d < 0) : pyPos n (d + n) = pyPos n d := by
  have a : 0 ≤ d + (n : Int) := by omega
  have b : d + (n : Int) < n := by omega
  have c : ¬ 0 ≤ d := by omega
  unfold pyPos
  simp only [if_pos a, if_pos b, if_neg c, if_pos h0]

theorem pyGet_neg {α : Type} (xs : List α) (d : Int) (h0 : -(len xs) ≤ d) (h1 : d < 0) : pyGet xs (d + len xs) = pyGet xs d := by
  unfold pyGet len
  rw [pyPos_neg _ d h0 h1]

theorem pyModify_neg {α : Type} (xs : List α) (d : Int) (f : α → Res α) (h0 : -(len xs) ≤ d) (h1 : d < 0) :
    pyModify xs (d + len xs) f = pyModify xs d f := by
  unfold pyModify len
  rw [pyPos_neg _ d h0 h1]

theorem pyRange_len (n : Int) (m : Nat) (h : n = m) : pyRange 0 n = (List.range' 0 m).map (fun k : Nat => (k : Int)) := by
  subst h
  have e : ((m : Int) - 0).toNat = m := by omega
  unfold pyRange
  rw [e, List.range_eq_range']
  simp only [Int.zero_add]

theorem idx_aux {α σ : Type} (xs : List α) (f : σ → Int → Res σ) (g : σ → Int × α → σ)
    (h : ∀ s i x, 0 ≤ i → i < len xs → pyGet xs i = .ok x → f s i = .ok (g s (i, x))) (rest : List α) :
    ∀ (pre : List α) (s : σ), xs = pre ++ rest →
      List.foldlM (m := Res) f s ((List.range' pre.length rest.length).map (fun k : Nat => (k : Int))) =
        .ok (List.foldl g s ((rest.zipIdx pre.length).map (fun p => ((p.2 : Int), p.1)))) := by
  induction rest with
  | nil => intro pre s _; rfl
  | cons x rest ih =>
    intro pre s hx
    have hg : xs[pre.length]? = some x := by rw [hx]; simp
    have hl := lt_of_get hg
    have e := h s (pre.length : Int) x (by omega) (by unfold len; omega) (pyGet_nat hg)
    have ih' := ih (pre ++ [x]) (g s ((pre.length : Int), x)) (by rw [hx]; simp)
    rw [List.length_append] at ih'
    rw [List.length_cons, List.range'_succ, List.map_cons, foldlM_cons, e, ok_bind, List.zipIdx_cons, List.map_cons, List.foldl_cons]
    exact ih'

/-- A loop over positions that reads the item is a loop over `enumerate`. -/
theorem foldlM_idx {α σ : Type} (xs : List α) (f : σ → Int → Res σ) (g : σ → Int × α → σ) (s : σ)
    (h : ∀ s i x, 0 ≤ i → i < len xs → pyGet xs i = .ok x → f s i = .ok (g s (i, x))) :
    List.foldlM (m := Res) f s (pyRange 0 (len xs)) = .ok (List.foldl g s (pyEnum xs)) := by
  rw [pyRange_len (len xs) xs.length rfl]
  exact idx_aux xs f g h xs [] s rfl

theorem enum_snd_aux {α : Type} (xs : List α) : ∀ k : Nat, ((xs.zipIdx k).map (fun p => ((p.2 : Int), p.1))).map Prod.snd = xs := by
  induction xs with
  | nil => intro k; rfl
  | cons x xs ih => intro k; rw [List.zipIdx_cons, List.map_cons, List.map_cons, ih]

theorem foldl_enum_snd {α σ : Type} (g : σ → α → σ) (xs : List α) (s : σ) :
    List.foldl (fun s (p : Int × α) => g s p.2) s (pyEnum xs) = List.foldl g s xs := by
  have e : (pyEnum xs).map Prod.snd = xs := enum_snd_aux xs 0
  calc List.foldl (fun s (p : Int × α) => g s p.2) s (pyEnum xs)
      = List.foldl g s ((pyEnum xs).map Prod.snd) := (List.foldl_map).symm
    _ = List.foldl g s xs := by rw [e]

theorem copy_acc {α : Type} (xs : List α) : ∀ acc : List α, List.foldl (fun out x => out ++ [x]) acc xs = acc ++ xs := by
  induction xs with
  | nil => intro acc; simp
  | cons x xs ih => intro acc; rw [List.foldl_cons, ih]; simp

theorem copy_nil {α : Type} (xs : List α) : List.foldl (fun out x => out ++ [x]) [] xs = xs := by
  rw [copy_acc]; rfl

theorem map_same {α : Type} (xs : List α) : List.map (fun x => x) xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, ih]

theorem ite_ok {α : Type} (c : Prop) [Decidable c] (a b : α) :
    (if c then (Except.ok a : Res α) else Except.ok b) = Except.ok (if c then a else b) := by
  split <;> rfl

theorem pyModify_nat {α : Type} {xs : List α} {k : Nat} {x : α} (h : xs[k]? = some x) (f : α → Res α) :
    pyModify xs (k : Int) f = (f x >>= fun y => .ok (xs.set k y)) := by
  unfold pyModify
  rw [pyPos_nat (lt_of_get h)]
  simp only [h, pure_eq_ok]

/-- A loop that replaces every item in place is `mapM`. -/
theorem modify_loop {α : Type} (f : α → Res α) (rest : List α) : ∀ pre : List α,
    List.foldlM (m := Res) (fun w i => pyModify w i (fun _ => pyGet w i >>= f)) (pre ++ rest)
      ((List.range' pre.length rest.length).map (fun k : Nat => (k : Int))) =
    (List.mapM (m := Res) f rest >>= fun ys => .ok (pre ++ ys)) := by
  induction rest with
  | nil => intro pre; rfl
  | cons x rest ih =>
    intro pre
    have hg : (pre ++ x :: rest)[pre.length]? = some x := by simp
    rw [List.length_cons, List.range'_succ, List.map_cons, foldlM_cons, mapM_cons', pyModify_nat hg, pyGet_nat hg, ok_bind]
    cases f x with
    | error e => rfl
    | ok y =>
      have hs : (pre ++ x :: rest).set pre.length y = (pre ++ [y]) ++ rest := by simp
      have ih' := ih (pre ++ [y])
      rw [List.length_append] at ih'
      rw [ok_bind, ok_bind, ok_bind, hs]
      refine ih'.trans ?_
      cases List.mapM (m := Res) f rest with
      | error e => rfl
      | ok ys => simp

theorem len1 {α : Type} {xs : List α} (h : len xs = 1) : ∃ x, xs = [x] := by
  rcases xs with _ | ⟨x, _ | ⟨y, t⟩⟩
  · first | (simp [len] at h; done) | (simp [len] at h; omega)
  · exact ⟨x, rfl⟩
  · first | (simp [len] at h; done) | (simp [len] at h; omega)

theorem len2 {α : Type} {xs : List α} (h : len xs = 2) : ∃ x y, xs = [x, y] := by
  rcases xs with _ | ⟨x, t⟩
  · first | (simp [len] at h; done) | (simp [len] at h; omega)
  · rw [len_cons] at h
    obtain ⟨y, rfl⟩ := len1 (xs := t) (by omega)
    exact ⟨x, y, rfl⟩

theorem len3 {α : Type} {xs : List α} (h : len xs = 3) : ∃ x y z, xs = [x, y, z] := by
  rcases xs with _ | ⟨x, t⟩
  · first | (simp [len] at h; done) | (simp [len] at h; omega)
  · rw [len_cons] at h
    obtain ⟨y, z, rfl⟩ := len2 (xs := t) (by omega)
    exact ⟨x, y, z, rfl⟩

theorem len4 {α : Type} {xs : List α} (h : len xs = 4) : ∃ x y z w, xs = [x, y, z, w] := by
  rcases xs with _ | ⟨x, t⟩
  · first | (simp [len] at h; done) | (simp [len] at h; omega)
  · rw [len_cons] at h
    obtain ⟨y, z, w, rfl⟩ := len3 (xs := t) (by omega)
    exact ⟨x, y, z, w, rfl⟩

theorem main : Prog.Statement := by
  intro F _ E self out
  by_cases ho : len out = 2
  · obtain ⟨x, y, rfl⟩ := len2 ho
    have o0 : pyGet [x, y] 0 = .ok x := rfl
    have o1 : pyGet [x, y] 1 = .ok y := rfl
    have r3 : pyRange 1 3 = [1, 2] := by decide
    have r4 : pyRange 1 4 = [1, 2, 3] := by decide
    have q1 : pyRange 0 1 = [0] := by decide
    have q2 : pyRange 0 2 = [0, 1] := by decide
    by_cases h3 : len self = 3
    · obtain ⟨a, b, c, rfl⟩ := len3 h3
      have g0 : ∀ a b c : Int, pyGet [a, b, c] 0 = .ok a := fun _ _ _ => rfl
      have g1 : ∀ a b c : Int, pyGet [a, b, c] 1 = .ok b := fun _ _ _ => rfl
      have g2 : ∀ a b c : Int, pyGet [a, b, c] 2 = .ok c := fun _ _ _ => rfl
      by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
        simp [New.adaptive_avg_pool2d, Old.adaptive_avg_pool2d, o0, o1, r3, q1, g0, g1, g2, hb, hc, loopStep, foldlM_cons]
    · by_cases h4 : len self = 4
      · obtain ⟨a, b, c, d, rfl⟩ := len4 h4
        have g0 : ∀ a b c d : Int, pyGet [a, b, c, d] 0 = .ok a := fun _ _ _ _ => rfl
        have g1 : ∀ a b c d : Int, pyGet [a, b, c, d] 1 = .ok b := fun _ _ _ _ => rfl
        have g2 : ∀ a b c d : Int, pyGet [a, b, c, d] 2 = .ok c := fun _ _ _ _ => rfl
        have g3 : ∀ a b c d : Int, pyGet [a, b, c, d] 3 = .ok d := fun _ _ _ _ => rfl
        by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> by_cases hd : d = 0 <;>
          simp [New.adaptive_avg_pool2d, Old.adaptive_avg_pool2d, o0, o1, r4, q2, g0, g1, g2, g3, hb, hc, hd, loopStep, foldlM_cons]
      · simp [New.adaptive_avg_pool2d, Old.adaptive_avg_pool2d, h3, h4]
  · simp [New.adaptive_avg_pool2d, Old.adaptive_avg_pool2d, ho]
