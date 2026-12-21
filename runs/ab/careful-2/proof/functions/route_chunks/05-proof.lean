theorem mem_zip {α : Type} (xs : List α) (k : Nat) (p : α × Nat) (h : p ∈ xs.zipIdx k) : p.1 ∈ xs := by
  induction xs generalizing k with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.zipIdx_cons, List.mem_cons] at h
    rcases h with h | h
    · subst h; simp
    · exact List.mem_cons_of_mem _ (ih _ h)

theorem mem_enum {α : Type} (xs : List α) (p : Int × α) (h : p ∈ pyEnum xs) : p.2 ∈ xs := by
  unfold pyEnum at h
  rw [List.mem_map] at h
  obtain ⟨q, hq, rfl⟩ := h
  exact mem_zip xs 0 q hq

theorem slice_map {α β : Type} (f : α → β) (xs : List α) (a b : Option Int) :
    pySlice (xs.map f) a b = (pySlice xs a b).map f := by
  simp only [pySlice, List.length_map, List.map_drop, List.map_take]

theorem slice_clamp {α : Type} (xs : List α) (s t : Int) (h : 0 ≤ t ∨ xs = []) :
    pySlice xs (some s) (some (min t (len xs))) = pySlice xs (some s) (some t) := by
  rcases h with h | h
  · have e : pyBound xs.length (min t (len xs)) = pyBound xs.length t := by
      unfold pyBound len
      rw [if_pos h, if_pos (by omega)]
      omega
    simp only [pySlice, e]
  · subst h; simp [pySlice]

theorem range_fact (b s : Int) (l : List Int) (h : pyRangeStep 0 b s = .ok l) (x : Int) (hx : x ∈ l) :
    0 ≤ x + s + 1 ∨ b < 0 := by
  unfold pyRangeStep at h
  split at h
  · cases h
  · split at h
    · cases h
      rw [List.mem_map] at hx
      obtain ⟨k, _, rfl⟩ := hx
      have : 0 ≤ (k : Int) * s := Int.mul_nonneg (by omega) (by omega)
      left; omega
    · cases h
      rw [List.mem_map] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      rw [List.mem_range] at hk
      by_cases hb : b < 0
      · exact .inr hb
      · exfalso
        have : (0 - b + -s - 1) / -s < 1 := Int.ediv_lt_of_lt_mul (by omega) (by omega)
        omega

theorem main : Prog.Statement := by
  intro F _ E name encoded e
  unfold New.route_chunks Old.route_chunks
  simp only [pure_eq_ok, bind_ok_right]
  apply bind_congr_right
  intro points _
  apply bind_congr_right
  intro l hl
  apply foldlM_congr
  rintro s ⟨i, x⟩ hx
  have hx' : x ∈ l := mem_enum l _ hx
  have hr : 0 ≤ x + e + 1 ∨ points = [] := by
    rcases range_fact _ _ _ hl x hx' with h | h
    · exact .inl h
    · right
      have := len_nonneg points
      exact len_eq_zero.mp (by omega)
  have hc := slice_clamp points x (x + e + 1) hr
  simp only [slice_map, hc, ← Int.add_assoc]
