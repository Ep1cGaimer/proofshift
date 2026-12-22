theorem set_keys (d : Dict String Bool) (k : String) (v : Bool) :
    (dictSet d k v).map Prod.fst = if ¬ (k ∈ d.map Prod.fst) then d.map Prod.fst ++ [k] else d.map Prod.fst := by
  induction d with
  | nil => simp [dictSet]
  | cons p d ih =>
    obtain ⟨a, w⟩ := p
    by_cases h : a = k
    · subst h; simp [dictSet]
    · have h' : ¬ k = a := fun e => h e.symm
      simp only [dictSet, if_neg h, List.map_cons, ih, List.mem_cons, h', false_or]
      split <;> simp

theorem main : Prog.Statement := by
  intro F _ E xs
  simp only [New._remove_duplication_in_list, Old._remove_duplication_in_list, dictOf, List.map_id']
  rw [List.foldl_map]
  exact foldl_rel (fun (s : Dict String Bool) (t : List String) => s.map Prod.fst = t) xs [] [] rfl
    (by intro s t x _ h; subst h; exact set_keys s x true)
