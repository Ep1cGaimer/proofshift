theorem main : Prog.Statement := by
  intro F _ E minutes tolls rate _
  simp [New.route_costs, Old.route_costs]
