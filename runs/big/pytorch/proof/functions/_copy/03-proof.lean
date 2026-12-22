theorem main : Prog.Statement := by
  intro F _ E self
  exact ((foldl_append_map (fun x : Int => x) self []).trans (by simp)).symm
