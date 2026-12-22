theorem pyGet_nat {α : Type} {xs : List α} {k : Nat} {x : α} (h : xs[k]? = some x) : pyGet xs (k : Int) = .ok x := by
  have hk : k < xs.length := (List.getElem?_eq_some_iff.mp h).1
  simp [pyGet, pyPos, h, hk]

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

theorem main : Prog.Statement := by
  intro F _ E a
  unfold New._af_invert Old._af_invert
  simp only [pure_eq_ok, bind_ok_right]
  rw [enum_fst a, foldlM_map']
  apply foldlM_congr
  intro s x hx
  simp only [get_enum hx, ok_bind]
