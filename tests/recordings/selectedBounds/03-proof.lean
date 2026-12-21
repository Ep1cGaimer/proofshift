theorem loop_aux {α σ : Type} (f : σ → α → σ) (xs : List α) : ∀ (pre : List α) (s : σ),
    List.foldlM (m := Res) (fun s i => jsGet (pre ++ xs) i >>= fun x => .ok (f s x)) s
      ((List.range' pre.length xs.length).map (fun k : Nat => (k : Int))) = .ok (xs.foldl f s) := by
  induction xs with
  | nil => intro pre s; rfl
  | cons x xs ih =>
    intro pre s
    have ih' := ih (pre ++ [x]) (f s x)
    have hx : jsGet (pre ++ x :: xs) (pre.length : Int) = .ok x := by simp [jsGet]
    rw [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton] at ih'
    rw [List.length_cons, List.range'_succ, List.map_cons, foldlM_cons, hx, ok_bind, ok_bind, List.foldl_cons]
    exact ih'

theorem loop {α σ : Type} (f : σ → α → σ) (xs : List α) (s : σ) :
    List.foldlM (m := Res) (fun s i => jsGet xs i >>= fun x => .ok (f s x)) s (pyRange 0 (len xs)) = .ok (xs.foldl f s) := by
  have h := loop_aux f xs [] s
  have e : pyRange 0 (len xs) = (List.range' 0 xs.length).map (fun k : Nat => (k : Int)) := by
    simp [pyRange, len, List.range_eq_range']
  rw [e]
  exact h

theorem four {F : Type} [Flt F] [JsNum F] (ps : List (F × F)) : ∀ a b c d : F,
    ps.foldl (fun (s : F × F × F × F) p => (JsNum.min2 s.1 p.2, JsNum.min2 s.2.1 p.1, JsNum.max2 s.2.2.1 p.2, JsNum.max2 s.2.2.2 p.1)) (a, b, c, d)
      = ((ps.map (·.2)).foldl JsNum.min2 a, (ps.map (·.1)).foldl JsNum.min2 b, (ps.map (·.2)).foldl JsNum.max2 c, (ps.map (·.1)).foldl JsNum.max2 d) := by
  induction ps with
  | nil => intros; rfl
  | cons p ps ih => intro a b c d; exact ih _ _ _ _

theorem main : Prog.Statement := by
  intro F _ _ _ E encoded
  unfold New.selectedBounds Old.selectedBounds
  cases h : thrown (E.polyline_decode encoded) with
  | error e =>
    refine ⟨rfl, ?_⟩
    intro hh
    have hh' : (Except.error e : Res (F × F × F × F)) = .error .undef := hh
    injection hh' with he
    subst he
    exact thrown_ne_undef (E.polyline_decode encoded) h
  | ok points =>
    refine ⟨?_, ok_ne_error _ _⟩
    simp only [ok_bind, pure_eq_ok, jsMin_pair, jsMax_pair]
    have h1 := loop (fun (s : F × F × F × F) (p : F × F) => (JsNum.min2 s.1 p.2, JsNum.min2 s.2.1 p.1, JsNum.max2 s.2.2.1 p.2, JsNum.max2 s.2.2.2 p.1)) points (Flt.lit 9218868437227405312, Flt.lit 9218868437227405312, Flt.lit 18442240474082181120, Flt.lit 18442240474082181120)
    rw [four] at h1
    rw [h1]
    rfl
