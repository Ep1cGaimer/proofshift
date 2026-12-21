theorem foldlM_mapped {α β σ : Type} (f : σ → β → Res σ) (g : α → β) (xs : List α) (s : σ) :
    List.foldlM (m := Res) f s (xs.map g) = List.foldlM (m := Res) (fun s x => f s (g x)) s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, foldlM_cons, foldlM_cons]
    exact bind_congr_right fun a _ => ih a

theorem res_assoc {α β γ : Type} (x : Res α) (f : α → Res β) (g : β → Res γ) :
    ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := by
  cases x <;> rfl

theorem const_fold {α : Type} (xs : List α) (acc : List String) :
    List.foldlM (m := Res) (fun out _ => .ok (out ++ [""])) acc xs = .ok (acc ++ xs.map (fun _ => "")) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => rw [foldlM_cons, ok_bind, ih]; simp

theorem main : Prog.Statement := by
  intro F _ E pieces roads radius
  unfold New.match_roads Old.match_roads
  cases roads with
  | nil =>
    simp only [len_nil, not_true_eq_false, not_false_eq_true, ite_true, if_true, foldlM_nil, ok_bind, pure_eq_ok, const_fold, List.nil_append]
  | cons r rs =>
    have h : ¬ (len (r :: rs) = 0) := by have := len_nonneg rs; simp; omega
    simp only [h, not_false_eq_true, not_true_eq_false, ite_false, if_false, pure_eq_ok, bind_ok_right, foldlM_mapped, Old.distance_meters, res_assoc, ok_bind]
    apply foldlM_congr
    intro s piece _
    cases hc : Shared.piece_center E piece with
    | error e => simp only [foldlM_cons, error_bind]
    | ok c => simp only [ok_bind]
