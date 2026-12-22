theorem pyGet_nat {α : Type} {xs : List α} {k : Nat} {x : α} (h : xs[k]? = some x) : pyGet xs (k : Int) = .ok x := by
  obtain ⟨hk, hv⟩ := List.getElem?_eq_some_iff.mp h
  simp [pyGet, pyPos, hk, hv]

theorem foldlM_map' {α β σ : Type} (g : α → β) (f : σ → β → Res σ) (xs : List α) (s : σ) :
    List.foldlM (m := Res) f s (xs.map g) = List.foldlM (m := Res) (fun s x => f s (g x)) s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, foldlM_cons, foldlM_cons]
    exact bind_congr_right fun a _ => ih a

theorem mapM_map' {α β γ : Type} (g : α → β) (f : β → Res γ) (xs : List α) :
    List.mapM (m := Res) f (xs.map g) = List.mapM (m := Res) (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, mapM_cons', mapM_cons', ih]

theorem enum_fst {α : Type} (xs : List α) : pyRange 0 (len xs) = (pyEnum xs).map Prod.fst := by
  have e : (Prod.fst ∘ fun p : α × Nat => ((p.2 : Int), p.1)) = (fun k : Nat => (k : Int)) ∘ Prod.snd := rfl
  unfold pyEnum pyRange len
  rw [List.map_map, e, ← List.map_map, List.zipIdx_map_snd, ← List.range_eq_range']
  simp

theorem mem_enum {α : Type} {xs : List α} {p : Int × α} (h : p ∈ pyEnum xs) :
    ∃ k : Nat, p.1 = (k : Int) ∧ xs[k]? = some p.2 := by
  unfold pyEnum at h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
  exact ⟨q.2, rfl, List.mem_zipIdx_iff_getElem?.mp hq⟩

theorem get_enum {α : Type} {xs : List α} {p : Int × α} (h : p ∈ pyEnum xs) : pyGet xs p.1 = .ok p.2 := by
  obtain ⟨k, h1, h2⟩ := mem_enum h
  rw [h1]; exact pyGet_nat h2

theorem pyModify_mid {α : Type} (d r : List α) (x : α) (f : α → Res α) (i : Int) (hi : i = len d) :
    pyModify (d ++ x :: r) i f = (f x >>= fun y => .ok (d ++ y :: r)) := by
  subst hi
  have h1 : pyPos (d ++ x :: r).length (len d) = some d.length := by
    unfold pyPos len
    rw [if_pos (by omega), if_pos (by rw [List.length_append, List.length_cons]; omega)]
    simp
  have h2 : (d ++ x :: r)[d.length]? = some x := by simp
  have h3 : ∀ y, (d ++ x :: r).set d.length y = d ++ y :: r := by intro y; simp [List.set_append]
  unfold pyModify
  rw [h1]
  simp only [h2, h3, pure_eq_ok]

theorem pyGet_zero {α : Type} (x : α) (xs : List α) : pyGet (x :: xs) 0 = .ok x :=
  pyGet_nat (xs := x :: xs) (k := 0) rfl

theorem slice_init {α : Type} (xs : List α) (z : α) : pySlice (xs ++ [z]) none (some (-1)) = xs := by
  have h : pyBound (xs ++ [z]).length (-1) = xs.length := by
    unfold pyBound
    rw [if_neg (by omega), List.length_append, List.length_cons, List.length_nil]
    omega
  unfold pySlice
  simp only [h, List.drop_zero]
  simp

def spec (p : Int) : Int → List Int → Res (List Int)
  | _, [] => .ok []
  | n, x :: xs => pyMod (x * n) p >>= fun y => spec p (n - 1) xs >>= fun ys => .ok (y :: ys)

theorem old_loop (p df : Int) (step : List Int × Int → Int → Res (List Int × Int))
    (hstep : ∀ h n c, step (h, n) c = (pyMod (c * n) p >>= fun y =>
      if y = 0 then .ok (h, n - 1) else pyModify h (df - n) (fun _ => .ok y) >>= fun h' => .ok (h', n - 1)))
    (xs : List Int) : ∀ (d : List Int) (n : Int) (h0 : List Int), h0 = d ++ List.replicate xs.length 0 → df - n = len d →
    List.foldlM (m := Res) step (h0, n) xs = (spec p n xs >>= fun ys => .ok (d ++ ys, n - len xs)) := by
  induction xs with
  | nil => intro d n h0 hh hn; subst hh; simp [spec]
  | cons x xs ih =>
    intro d n h0 hh hn
    subst hh
    rw [foldlM_cons, hstep, spec]
    cases hy : pyMod (x * n) p with
    | error e => simp
    | ok y =>
      have key : (if y = 0 then Except.ok (d ++ List.replicate (x :: xs).length 0, n - 1)
          else pyModify (d ++ List.replicate (x :: xs).length 0) (df - n) (fun _ => .ok y) >>= fun h' => .ok (h', n - 1))
          = (.ok ((d ++ [y]) ++ List.replicate xs.length 0, n - 1) : Res (List Int × Int)) := by
        rw [List.length_cons, List.replicate_succ]
        by_cases h : y = 0
        · subst h; simp
        · rw [if_neg h, pyModify_mid _ _ _ _ _ hn]; simp
      simp only [ok_bind]
      rw [key, ok_bind, ih (d ++ [y]) (n - 1) _ rfl (by rw [len_append, len_cons, len_nil]; omega)]
      cases spec p (n - 1) xs with
      | error e => simp
      | ok ys =>
        have e : n - 1 - len xs = n - (len xs + 1) := by omega
        simp [e]

theorem new_map (p n : Int) (xs : List Int) : ∀ k : Nat,
    List.mapM (m := Res) (fun q : Int × Int => pyMod ((n - q.1) * q.2) p) ((xs.zipIdx k).map (fun p => ((p.2 : Int), p.1)))
      = spec p (n - k) xs := by
  induction xs with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : n - ((k + 1 : Nat) : Int) = n - k - 1 := by omega
    rw [List.zipIdx_cons, List.map_cons, mapM_cons', ih (k + 1), spec, e, Int.mul_comm x]

theorem main : Prog.Statement := by
  intro F _ E f p K
  unfold New.gf_diff Old.gf_diff Old.gf_degree
  rcases List.eq_nil_or_concat f with rfl | ⟨xs, z, rfl⟩
  · first | rfl | simp [pyRange, pySlice, pyBound, Shared.gf_strip]
  · have hn : len (xs ++ [z]) - 1 = len xs := by rw [len_append, len_cons, len_nil]; omega
    have hget : ∀ q ∈ pyEnum xs, pyGet (xs ++ [z]) q.1 = .ok q.2 := by
      intro q hq
      obtain ⟨k, h1, h2⟩ := mem_enum hq
      rw [h1]
      apply pyGet_nat
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h2).1, h2]
    have hnew : List.mapM (m := Res) (fun i => pyGet (xs ++ [z]) i >>= fun u => pyMod ((len xs - i) * u) p) (pyRange 0 (len xs))
        = spec p (len xs) xs := by
      rw [enum_fst xs, mapM_map', mapM_congr (g := fun q : Int × Int => pyMod ((len xs - q.1) * q.2) p) _
        (fun q hq => by rw [hget q hq, ok_bind])]
      have := new_map p (len xs) xs 0
      simpa [pyEnum] using this
    simp only [List.concat_eq_append, hn, slice_init, pure_eq_ok, bind_ok_right]
    rw [hnew, old_loop p (len xs) _ ?_ xs [] (len xs) _ (by simp [len]) (by simp)]
    · cases spec p (len xs) xs with
      | error e => simp
      | ok ys =>
        cases ys with
        | nil => simp [Shared.gf_strip]
        | cons y ys =>
          have hl : ¬ (len (y :: ys) = 0) := by have := len_nonneg ys; rw [len_cons]; omega
          by_cases hy : y = 0
          · subst hy; simp only [hl, pyGet_zero, ok_bind, List.nil_append]; simp
          · simp only [hl, pyGet_zero, ok_bind, List.nil_append, Shared.gf_strip]; simp [hy]
    · intro h n c
      cases pyMod (c * n) p with
      | error e => simp
      | ok y => by_cases hy : y = 0 <;> simp [hy]
