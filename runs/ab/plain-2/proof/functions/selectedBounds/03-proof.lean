theorem bounds {F : Type} [NL.Flt F] [NL.JsNum F] (pts : List (F × F)) (a b c d : F) :
    pts.foldl (fun (s : F × F × F × F) (p : F × F) =>
      (JsNum.min2 s.1 p.2, JsNum.min2 s.2.1 p.1, JsNum.max2 s.2.2.1 p.2, JsNum.max2 s.2.2.2 p.1)) (a, b, c, d) =
    ((pts.map fun p => p.2).foldl JsNum.min2 a, (pts.map fun p => p.1).foldl JsNum.min2 b,
     (pts.map fun p => p.2).foldl JsNum.max2 c, (pts.map fun p => p.1).foldl JsNum.max2 d) := by
  induction pts generalizing a b c d with
  | nil => rfl
  | cons p ps ih => exact ih _ _ _ _

theorem main : Prog.Statement := by
  intro F _ _ _ E encoded
  constructor
  · simp only [New.selectedBounds, Old.selectedBounds, jsMin_pair, jsMax_pair, pure_eq_ok]
    cases NL.thrown (E.polyline_decode encoded) with
    | error e => rfl
    | ok pts => exact congrArg Except.ok (bounds pts _ _ _ _)
  · unfold Old.selectedBounds
    exact bind_ne_undef (thrown_ne_undef _) fun _ _ => ok_ne_error _ _
