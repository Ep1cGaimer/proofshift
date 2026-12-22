theorem main : Prog.Statement := by
  intro F _ E self
  simp only [New._copy]; exact ((foldl_append_map (fun x : Int => x) self []).trans (by simp)).symm
