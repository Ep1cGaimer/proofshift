theorem main : Prog.Statement := by
  intro F _ E stops hlen
  unfold New.firstVisits Old.firstVisits
  simp only [pure_eq_ok, bind_ok_right]
  have hn : Machine.toInt (Machine.ofInt (len stops) : Int32) = len stops := toInt_len (by decide) hlen
  have hz : Machine.toInt (0 : Int32) = 0 := rfl
  obtain ⟨s, hs, hr⟩ := foldlM_positions (α := Int32)
    (f := fun (out : List String) i =>
      loopStep (ρ := Empty) (fun seen j => idx .index stops (Machine.toInt j) >>= fun a => idx .index stops (Machine.toInt i) >>= fun b =>
        if a = b then .ok (.stop true) else .ok (.next seen)) false (mRange 0 i) >>= fun st =>
      match st with
      | .inl seen => (if ¬(seen = true) then idx .index stops (Machine.toInt i) >>= fun u => .ok (out ++ [u]) else .ok out)
      | .inr r => nomatch r)
    (g := fun (st : Dict String Bool × List String) stop =>
      if ¬(dictHas st.1 stop = true) then (dictSet st.1 stop true, st.2 ++ [stop]) else st)
    (fun pre out st => out = st.2 ∧ ∀ x, dictHas st.1 x = decide (x ∈ pre)) stops 0 _ [] ([], []) rfl hn
    ⟨rfl, fun x => by simp [dictHas]⟩
    (by
      intro pre x post i out st hx hi hr
      obtain ⟨rfl, hr⟩ := hr
      have hget : idx .index stops (Machine.toInt i) = .ok x := by
        rw [hi, len, idx_eq_ok (by rw [hx]; simp)]
        simp [hx]
      have hlook := lookups .index stops 0 i Machine.toInt (by decide) (by rw [hi, hx, len_append]; have := len_nonneg (x :: post); omega) (fun _ _ => rfl)
      have htake : (stops.drop (Machine.toInt (0 : Int32)).toNat).take (Machine.toInt i - Machine.toInt (0 : Int32)).toNat = pre := by
        rw [hz, hi, hx]; simp [len]
      rw [htake] at hlook
      rw [loopStep_lookup (ρ := Empty) (fun seen _ a => idx .index stops (Machine.toInt i) >>= fun b => if a = b then .ok (.stop true) else .ok (.next seen)) _ _ _ hlook]
      simp only [hget, ok_bind]
      rw [loopStep_find (fun p : Int32 × String => p.2) (fun _ => true)]
      have hfound : (((mRange 0 i).zip pre).find? fun p => decide (p.2 = x)).isSome = decide (x ∈ pre) := by
        have hl : pre.length ≤ (mRange 0 i).length := by
          have := congrArg List.length hlook
          simp only [List.length_map] at this
          omega
        have hs : ((mRange 0 i).zip pre).map Prod.snd = pre := List.map_snd_zip hl
        rw [Bool.eq_iff_iff, List.find?_isSome, decide_eq_true_iff]
        constructor
        · rintro ⟨p, hp, hpx⟩
          rw [← hs, List.mem_map]
          exact ⟨p, hp, by simpa using hpx⟩
        · intro hm
          rw [← hs, List.mem_map] at hm
          obtain ⟨p, hp, hpx⟩ := hm
          exact ⟨p, hp, by simpa using hpx⟩
      have hhas : ∀ (d : Dict String Bool) (y : String), dictHas (dictSet d x true) y = (decide (x = y) || dictHas d y) := by
        intro d y
        simp only [dictHas, dictGet?_set]
        by_cases h : x = y <;> simp [h]
      by_cases hm : x ∈ pre
      · have g1 : (if ¬(dictHas st.1 x = true) then (dictSet st.1 x true, st.2 ++ [x]) else st) = st :=
          ite_eq_right fun h => h (by simp [hr, hm])
        refine ⟨st.2, ?_, (congrArg Prod.snd g1).symm, fun y => ?_⟩
        · cases hf : ((mRange 0 i).zip pre).find? fun p => decide (p.2 = x) with
          | none => rw [hf] at hfound; simp [hm] at hfound
          | some p => simp
        · refine ((congrArg (fun s : Dict String Bool × List String => dictHas s.1 y) g1).trans (hr y)).trans ?_
          by_cases hy : y = x <;> simp [hy, hm]
      · have g1 : (if ¬(dictHas st.1 x = true) then (dictSet st.1 x true, st.2 ++ [x]) else st) = (dictSet st.1 x true, st.2 ++ [x]) :=
          ite_eq_left (by simp [hr, hm])
        refine ⟨st.2 ++ [x], ?_, (congrArg Prod.snd g1).symm, fun y => ?_⟩
        · cases hf : ((mRange 0 i).zip pre).find? fun p => decide (p.2 = x) with
          | some p => rw [hf] at hfound; simp [hm] at hfound
          | none => simp
        · refine ((congrArg (fun s : Dict String Bool × List String => dictHas s.1 y) g1).trans ((hhas _ y).trans (congrArg _ (hr y)))).trans ?_
          by_cases hy : x = y
          · simp [hy]
          · have hy' : ¬ y = x := fun h => hy h.symm
            simp [hy, hy'])
  refine Eq.trans ?_ (Eq.trans (congrArg Except.ok hr.1.symm) hs.symm)
  congr 2
