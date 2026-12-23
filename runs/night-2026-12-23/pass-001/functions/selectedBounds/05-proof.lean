theorem main : Prog.Statement := by
  intro F _ _ _ E encoded
  constructor
  · rfl
  · unfold Old.selectedBounds
    apply NL.bind_ne_undef (NL.thrown_ne_undef (E.polyline_decode encoded))
    intro points _
    exact NL.ok_ne_error _ _
