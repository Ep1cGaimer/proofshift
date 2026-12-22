theorem get_nat (xs : List Int) (k : Nat) (h : k < xs.length) : pyGet xs (k : Int) = .ok (xs.getD k 0) := by
  simp [pyGet, pyPos, h]

theorem get_elem (xs : List Int) (k : Nat) (h : k < xs.length) : pyGet xs (k : Int) = .ok xs[k] := by
  simp [pyGet, pyPos, h]

theorem copy_eq {F : Type} [Flt F] (E : Ext F) (xs : List Int) : Old._copy E xs = xs := by
  have h := foldl_append_map (fun x : Int => x) xs []
  simpa [Old._copy] using h

theorem map_same (xs : List Int) : xs.map (fun x => x) = xs := by simp

theorem modify_nat (xs : List Int) (k : Nat) (f : Int → Res Int) (h : k < xs.length) :
    pyModify xs (k : Int) f = (f (xs.getD k 0) >>= fun y => .ok (xs.set k y)) := by
  simp [pyModify, pyPos, h]

theorem wrap_if {F : Type} [Flt F] (E : Ext F) (d n : Int) :
    (if d < 0 ∨ n ≤ d then Shared.maybe_wrap_dim E d n true else .ok d) = Shared.maybe_wrap_dim E d n true := by
  by_cases h : d < 0 ∨ n ≤ d
  · rw [if_pos h]
  · rw [if_neg h]
    have h1 : ¬ n ≤ 0 := by omega
    have h2 : ¬ (d < -n ∨ n - 1 < d) := by omega
    have h3 : ¬ d < 0 := by omega
    simp only [Shared.maybe_wrap_dim, h1, h2, h3, if_false, pure_eq_ok]

theorem wrap_range {F : Type} [Flt F] (E : Ext F) (d n r : Int) (hn : 0 ≤ n) :
    Shared.maybe_wrap_dim E d n true = .ok r → (0 ≤ r ∧ r < n) ∨ (n = 0 ∧ r = 0) := by
  unfold Shared.maybe_wrap_dim
  simp only [not_true_eq_false, if_false, pure_eq_ok, error_bind]
  split <;> split <;> intro h <;> first
    | (cases h; done)
    | (injection h with h; split at h <;> omega)

theorem swap_new (xs : List Int) (a b : Nat) (ha : a < xs.length) (hb : b < xs.length) :
    (pyModify xs (a : Int) (fun _ => pyGet xs (b : Int)) >>= fun ys => pyModify ys (b : Int) (fun _ => pyGet xs (a : Int))) =
      .ok ((xs.set a (xs.getD b 0)).set b (xs.getD a 0)) := by
  have hb' : ∀ v, b < (xs.set a v).length := by
    intro v
    simpa using hb
  simp only [modify_nat xs a _ ha, get_nat xs a ha, get_nat xs b hb, ok_bind]
  rw [modify_nat _ b _ (hb' _)]
  rfl

theorem swap_old (xs : List Int) (a b : Nat) (ha : a < xs.length) (hb : b < xs.length) (hab : a ≠ b) :
    List.foldlM (m := Res) (fun (out : List Int) (i : Int) =>
      if i = (a : Int) then (pyGet xs (b : Int) >>= fun u => .ok (out ++ [u]))
      else if i = (b : Int) then (pyGet xs (a : Int) >>= fun u => .ok (out ++ [u]))
      else (pyGet xs i >>= fun u => .ok (out ++ [u]))) [] (pyRange 0 (len xs)) =
      .ok ((xs.set a (xs.getD b 0)).set b (xs.getD a 0)) := by
  rw [foldlM_congr (g := fun (out : List Int) (i : Int) => .ok (out ++
    [(fun i : Int => if i = (a : Int) then xs.getD b 0 else if i = (b : Int) then xs.getD a 0 else xs.getD i.toNat 0) i]))]
  · rw [foldlM_ok (fun (out : List Int) (i : Int) => out ++
      [(fun i : Int => if i = (a : Int) then xs.getD b 0 else if i = (b : Int) then xs.getD a 0 else xs.getD i.toNat 0) i]),
      foldl_append_map, List.nil_append]
    congr 1
    apply List.ext_getElem
    · simp [pyRange, len]
    · intro k h1 h2
      have hk : k < xs.length := by simpa using h2
      by_cases h3 : k = a
      · subst h3
        simp [pyRange, List.getElem_set, hab, Ne.symm hab]
      · have h3' : ¬ (k : Int) = (a : Int) := by omega
        by_cases h4 : k = b
        · subst h4
          simp [pyRange, List.getElem_set, h3, h3', Ne.symm h3]
        · have h4' : ¬ (k : Int) = (b : Int) := by omega
          simp [h3', h4', pyRange, List.getElem_set, h3, Ne.symm h3, h4, Ne.symm h4, hk]
  · intro out i hi
    have hi' : ∃ k : Nat, k < xs.length ∧ (k : Int) = i := by simpa [pyRange, len] using hi
    obtain ⟨k, hk, rfl⟩ := hi'
    by_cases h1 : (k : Int) = (a : Int)
    · simp only [if_pos h1, get_nat xs b hb, ok_bind]
    · by_cases h2 : (k : Int) = (b : Int)
      · simp only [if_neg h1, if_pos h2, get_nat xs a ha, ok_bind]
      · simp only [if_neg h1, if_neg h2, get_nat xs k hk, ok_bind]
        rfl

theorem main : Prog.Statement := by
  intro F _ E self dim0 dim1
  unfold New.transpose Old.transpose
  simp only [pure_eq_ok, bind_ok_right, wrap_if, copy_eq, map_same]
  apply bind_congr_right
  intro a ha
  apply bind_congr_right
  intro b hb
  by_cases hab : a = b
  · simp only [hab, not_true_eq_false, if_false, if_true]
  · simp only [hab, not_false_eq_true, if_true, if_false]
    have ra := wrap_range E _ _ _ (len_nonneg self) ha
    have rb := wrap_range E _ _ _ (len_nonneg self) hb
    have ha0 : 0 ≤ a := by omega
    have hb0 : 0 ≤ b := by omega
    have ha1 : a < len self := by omega
    have hb1 : b < len self := by omega
    obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le ha0
    obtain ⟨b', rfl⟩ := Int.eq_ofNat_of_zero_le hb0
    simp only [len] at ha1 hb1
    have ha2 : a' < self.length := by omega
    have hb2 : b' < self.length := by omega
    have hab2 : a' ≠ b' := by omega
    exact (swap_new self a' b' ha2 hb2).trans (swap_old self a' b' ha2 hb2 hab2).symm
