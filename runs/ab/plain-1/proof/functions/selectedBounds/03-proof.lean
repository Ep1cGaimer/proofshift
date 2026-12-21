theorem four {F : Type} [NL.Flt F] [NL.JsNum F] (pts : List (F × F)) (a b c d : F) :
    pts.foldl (fun (s : F × F × F × F) p => (NL.JsNum.min2 s.1 p.2, NL.JsNum.min2 s.2.1 p.1, NL.JsNum.max2 s.2.2.1 p.2, NL.JsNum.max2 s.2.2.2 p.1)) (a, b, c, d)
      = (pts.foldl (fun s p => NL.JsNum.min2 s p.2) a, pts.foldl (fun s p => NL.JsNum.min2 s p.1) b,
         pts.foldl (fun s p => NL.JsNum.max2 s p.2) c, pts.foldl (fun s p => NL.JsNum.max2 s p.1) d) := by
  induction pts generalizing a b c d with
  | nil => rfl
  | cons p ps ih => simp only [List.foldl_cons, ih]

theorem main : Prog.Statement := by
  intro F _ _ _ E encoded
  unfold New.selectedBounds Old.selectedBounds
  constructor
  · refine bind_congr_right fun pts _ => ?_
    dsimp only
    simp only [jsMin_pair, jsMax_pair]
    simp only [four, jsMin_eq_fold, jsMax_eq_fold, List.foldl_map]
  · exact bind_ne_undef (thrown_ne_undef _) fun _ _ => ok_ne_error _ _
