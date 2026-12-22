theorem main : Prog.Statement := by
  intro F _ E waits ranks _ hr hub
  unfold New.waits_at_ranks Old.waits_at_ranks at *
  cases ranks with
  | nil => rfl
  | cons r rs =>
    have hn : Machine.toInt (Machine.ofInt (len (r :: rs)) : UInt64) = len (r :: rs) :=
      toInt_len (by decide) (by simp only [Machine.hi]; omega)
    have h0 : ¬ (Machine.ofInt (len (r :: rs)) : UInt64) = 0 := by
      intro h
      rw [h, len_cons] at hn
      have h1 : Machine.toInt (0 : UInt64) = 0 := rfl
      have := len_nonneg rs
      omega
    simp only [h0, ite_false]
    cases hs : cSortF waits with
    | error e => simp [foldlM_cons, hs]
    | ok sorted => simp [hs]
