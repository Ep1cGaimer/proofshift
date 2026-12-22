theorem main : Prog.Statement := by
  intro F _ E orders depots _ hlen _
  unfold New.depot_for_orders Old.depot_for_orders
  simp only [pure_eq_ok, bind_ok_right]
  have hn := size_as_int_le depots hlen
  generalize (conv (Machine.ofInt (len depots) : UInt64) : Int32) = n at hn
  have h := lookups .ub depots 0 n (fun i => Machine.toInt (conv i : UInt64)) (by decide) hn
    (fun i hi => toInt_conv_i32_u64 (by have := (mem_mRange hi).1; exact this))
  rw [foldlM_lookup (fun (first : Dict Int32 Int32) i (d : Depot F) =>
      .ok (if ¬(dictHas first d.road = true) then dictSet first d.road i else first)) _ _ _ h, foldlM_ok, ok_bind]
  rw [← foldlM_ok]
  apply foldlM_congr
  intro out order _
  rw [loopStep_lookup (ρ := Empty) (fun found i (d : Depot F) => if d.road = order.road then .ok (.stop i) else .ok (.next found)) _ _ _ h,
    loopStep_find (fun p : Int32 × Depot F => p.2.road) (fun p => p.1),
    first_by (fun p : Int32 × Depot F => p.2.road) (fun p => p.1)]
  rfl
