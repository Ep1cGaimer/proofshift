theorem main : Prog.Statement := by
  intro F _ E waits ranks _
  simp [New.waitsAtRanks, Old.waitsAtRanks]
