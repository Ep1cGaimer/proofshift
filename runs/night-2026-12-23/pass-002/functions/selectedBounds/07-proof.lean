theorem indexed_fold {α σ : Type} (xs : List α) (d : α)
    (f : σ → α → σ) (s : σ) :
    List.foldlM (m := NL.Res)
      (fun st i => do
        let x ← NL.jsGet xs i
        Except.ok (f st x))
      s (NL.pyRange 0 (NL.len xs)) =
      .ok (xs.foldl f s) := by
  have values :
      (NL.pyRange 0 (NL.len xs)).map
        (fun i => (xs[i.toNat]?).getD d) = xs := by
    apply List.ext_getElem
    · simp [NL.pyRange, NL.len]
    · intro i hi hj
      have hix : i < xs.length := by
        simpa [NL.pyRange, NL.len] using hi
      simp [NL.pyRange, NL.len, hix]
  have lookup :
      ∀ i ∈ NL.pyRange 0 (NL.len xs),
        NL.jsGet xs i = .ok ((xs[i.toNat]?).getD d) := by
    intro i hi
    unfold NL.pyRange at hi
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
    have hkn : k < xs.length := by
      simpa [NL.len] using List.mem_range.mp hk
    simp [NL.jsGet, hkn]
  calc
    _ = List.foldlM (m := NL.Res)
        (fun st i => .ok (f st ((xs[i.toNat]?).getD d)))
        s (NL.pyRange 0 (NL.len xs)) := by
      apply NL.foldlM_congr
      intro st i hi
      simp [lookup i hi]
    _ = .ok ((NL.pyRange 0 (NL.len xs)).foldl
        (fun st i => f st ((xs[i.toNat]?).getD d)) s) :=
      NL.foldlM_ok _ _ _
    _ = .ok (xs.foldl f s) := by
      rw [← NL.foldl_map_list, values]

theorem main : Prog.Statement := by
  intro F _ _ _ E encoded
  constructor
  · unfold New.selectedBounds Old.selectedBounds
    apply NL.bind_congr_right
    intro points _
    simp only [NL.jsMin_pair, NL.jsMax_pair, NL.pure_eq_ok]
    rw [indexed_fold
      (xs := points)
      (d := (NL.Flt.lit 9218868437227405312,
             NL.Flt.lit 18442240474082181120))
      (f := fun (st : F × F) (p : F × F) =>
        (NL.JsNum.min2 st.1 p.1, NL.JsNum.max2 st.2 p.1))
      (s := (NL.Flt.lit 9218868437227405312,
             NL.Flt.lit 18442240474082181120))]
    simp [NL.foldl_pair, NL.jsMin, NL.jsMax, NL.foldl_map_list]
    constructor
    · exact NL.foldl_project (fun s : F × F => s.1)
        (fun _ _ => rfl) _ _
    · exact NL.foldl_project (fun s : F × F => s.2)
        (fun _ _ => rfl) _ _
  · unfold Old.selectedBounds
    apply NL.bind_ne_undef (NL.thrown_ne_undef _)
    intro points _
    exact NL.ok_ne_error _ _
