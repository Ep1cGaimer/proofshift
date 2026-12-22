theorem main : Prog.Statement := by
  intro F _ E f m K
  unfold New.dup_inflate New._dup_inflate_ints Old.dup_inflate
  first
    | (simp only [pure_eq_ok, bind_ok_right]; done)
    | (simp only [pure_eq_ok, bind_ok_right]; rfl)
