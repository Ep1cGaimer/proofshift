theorem get0 (a : Int) (t : List Int) : pyGet (a :: t) (0 : Int) = .ok a := by
  unfold pyGet pyPos
  rw [if_pos (by omega), if_pos (by simp only [List.length_cons]; omega)]
  rfl

theorem lne (a : Int) (t : List Int) : ¬ (len (a :: t) = (0 : Int)) := by
  simp only [len, List.length_cons]; omega

theorem main : Prog.Statement := by
  intro F _ E f p
  unfold New.gf_from_int_poly Old.gf_from_int_poly Old.gf_trunc
  simp only [pure_eq_ok, bind_ok_right]
  refine bind_congr_right fun h _ => ?_
  cases h with
  | nil => simp [Shared.gf_strip]
  | cons a t =>
    by_cases ha : a = 0
    · subst ha
      simp only [lne, get0, not_false_eq_true, not_true_eq_false, if_false, if_true, ok_bind, pure_eq_ok,
        decide_false, Bool.false_eq_true]
    · unfold Shared.gf_strip
      simp only [lne, get0, ha, not_false_eq_true, not_true_eq_false, if_false, if_true, ok_bind, pure_eq_ok, decide_true]
