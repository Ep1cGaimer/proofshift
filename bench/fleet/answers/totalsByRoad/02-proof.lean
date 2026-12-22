theorem main : Prog.Statement := by
  intro F _ E orders roads _ _
  simp only [New.totalsByRoad, Old.totalsByRoad]
  apply foldl_congr
  intro out road _
  have h := total_by (fun o : Order F => o.road) (fun o => o.kg) (fun a b : Int32 => a + b) (0 : Int32) (fun v => by grind) orders [] road
  simp only [dictGet?_nil, Option.getD_none] at h
  rw [← h]
  refine congrArg (fun d : Dict String Int32 => out ++ [(dictGet? d road).getD 0]) (foldl_congr orders [] fun d o _ => ?_)
  cases dictGet? d o.road <;> rfl
