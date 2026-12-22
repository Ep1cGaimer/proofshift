theorem content {F : Type} [Flt F] (E : Ext F) (f : List Int) (K : Unit) :
    New._dup_content_ints E f K = Old.dup_content E f K := by
  cases f with
  | nil => rfl
  | cons x xs =>
    have h : ¬ (len (x :: xs) = 0) := by
      have := len_nonneg xs
      rw [len_cons]; omega
    unfold New._dup_content_ints Old.dup_content
    rw [if_neg (not_not_intro h)]

theorem main : Prog.Statement := by
  intro F _ E f g K
  unfold New.dup_extract Old.dup_extract
  simp only [content, pure_eq_ok]
  cases Old.dup_content E f K with
  | error e => rfl
  | ok fc =>
    cases Old.dup_content E g K with
    | error e => rfl
    | ok gc =>
      simp only [ok_bind]
      generalize E.ring_gcd fc gc = d
      by_cases h0 : d = 0
      · simp [h0]
      · by_cases h1 : d = 1
        · simp [h1]
        · simp only [h0, h1, not_true_eq_false, not_false_eq_true, or_self, and_self, if_true, if_false]
          cases Shared.dup_exquo_ground E f d K with
          | error e => rfl
          | ok a =>
            cases Shared.dup_exquo_ground E g d K with
            | error e => rfl
            | ok b => rfl
