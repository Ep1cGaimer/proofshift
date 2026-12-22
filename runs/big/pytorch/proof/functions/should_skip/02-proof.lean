theorem main : Prog.Statement := by
  intro F _ E tensor
  match tensor with
  | [] => simp [New.should_skip, Old.should_skip, Old.numel]
  | [x] => simp [New.should_skip, Old.should_skip, Old.numel, pyGet, pyPos]
  | x :: y :: ys =>
    have h : ¬ (len (x :: y :: ys) = 1) := by
      have := len_nonneg ys
      simp only [len_cons]
      omega
    simp only [New.should_skip, Old.should_skip, h, if_false, and_false, decide_false, pure_eq_ok, ok_bind]
