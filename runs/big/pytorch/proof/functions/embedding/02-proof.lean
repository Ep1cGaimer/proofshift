theorem copy_eq {F : Type} [Flt F] (E : Ext F) (xs : List Int) : Old._copy E xs = xs := by
  have h := foldl_append_map (fun x : Int => x) xs []
  simpa [Old._copy] using h

theorem map_same (xs : List Int) : xs.map (fun x => x) = xs := by simp

theorem main : Prog.Statement := by
  intro F _ E weight indices p s q
  by_cases hw : len weight = 2
  · match weight, hw with
    | [a, b], _ =>
      have h2 : len [a, b] = 2 := rfl
      have g0 : pyGet [a, b] 0 = .ok a := rfl
      have g1 : pyGet [a, b] 1 = .ok b := rfl
      have hr : pyRange 0 2 = [0, 1] := rfl
      match indices with
      | [i] =>
        have h1 : len [i] = 1 := rfl
        have hm : Old.maybe_wrap_dim E 0 2 true = .ok 0 := by simp [Old.maybe_wrap_dim]
        have hn : Old.multiply_integers E [i] = i := by simp [Old.multiply_integers]
        simp [New.embedding, Old.embedding, Old.index_select, h1, h2, g1, hr, hm, hn, foldlM_cons, -len_cons, -len_nil]
      | [] =>
        have h1 : ¬ (len ([] : List Int) = 1) := by simp
        simp only [New.embedding, Old.embedding, h1, h2, g1, not_true_eq_false, if_false, ok_bind, pure_eq_ok, copy_eq, map_same]
      | i :: j :: t =>
        have h1 : ¬ (len (i :: j :: t) = 1) := by
          have := len_nonneg t
          simp only [len_cons]
          omega
        simp only [New.embedding, Old.embedding, h1, h2, g1, not_true_eq_false, if_false, ok_bind, pure_eq_ok, copy_eq, map_same]
    | [], h => simp at h
    | [_], h => simp at h
    | _ :: _ :: _ :: t, h =>
      have := len_nonneg t
      simp only [len_cons] at h
      omega
  · simp only [New.embedding, Old.embedding, hw, not_false_eq_true, if_true, error_bind]
