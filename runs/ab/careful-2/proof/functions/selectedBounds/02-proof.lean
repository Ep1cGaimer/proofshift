theorem range_loop_aux {α σ : Type} (f : σ → α → σ) (ys : List α) : ∀ (pre : List α) (s : σ),
    List.foldlM (m := Res) (fun s (k : Nat) => jsGet (pre ++ ys) ((0 : Int) + (k : Int)) >>= fun x => .ok (f s x)) s
      (List.range' pre.length ys.length) = .ok (ys.foldl f s) := by
  induction ys with
  | nil => intro pre s; rfl
  | cons y ys ih =>
    intro pre s
    have hg : jsGet (pre ++ y :: ys) ((0 : Int) + ((pre.length : Nat) : Int)) = .ok y := by
      simp [jsGet]
    have h := ih (pre ++ [y]) (f s y)
    simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton] at h
    rw [List.length_cons, List.range'_succ, foldlM_cons, hg, ok_bind, ok_bind, List.foldl_cons]
    exact h

theorem range_loop {α σ : Type} (f : σ → α → σ) (xs : List α) (s : σ) :
    List.foldlM (m := Res) (fun s i => jsGet xs i >>= fun x => .ok (f s x)) s (pyRange 0 (len xs))
      = .ok (xs.foldl f s) := by
  have h := range_loop_aux f xs [] s
  have e : ((len xs - 0).toNat) = xs.length := by simp [len]
  rw [pyRange, e, List.foldlM_map, List.range_eq_range']
  exact h

theorem quad {F : Type} [Flt F] [JsNum F] (xs : List (F × F)) : ∀ (a b c d : F),
    xs.foldl (fun (s : F × F × F × F) p => (JsNum.min2 s.1 p.2, JsNum.min2 s.2.1 p.1, JsNum.max2 s.2.2.1 p.2, JsNum.max2 s.2.2.2 p.1)) (a, b, c, d)
      = ((xs.map (fun p => p.2)).foldl JsNum.min2 a, (xs.map (fun p => p.1)).foldl JsNum.min2 b,
         (xs.map (fun p => p.2)).foldl JsNum.max2 c, (xs.map (fun p => p.1)).foldl JsNum.max2 d) := by
  induction xs with
  | nil => intros; rfl
  | cons x xs ih => intro a b c d; simp only [List.foldl_cons, List.map_cons]; exact ih _ _ _ _

theorem main : Prog.Statement := by
  intro F _ _ _ E encoded
  constructor
  · unfold New.selectedBounds Old.selectedBounds
    apply bind_congr_right
    intro points _
    simp only [jsMin_pair, jsMax_pair, pure_eq_ok]
    rw [range_loop (fun (s : F × F × F × F) (p : F × F) => (JsNum.min2 s.1 p.2, JsNum.min2 s.2.1 p.1, JsNum.max2 s.2.2.1 p.2, JsNum.max2 s.2.2.2 p.1)) points, quad]
    rfl
  · unfold Old.selectedBounds
    exact bind_ne_undef (thrown_ne_undef _) fun _ _ => ok_ne_error _ _
