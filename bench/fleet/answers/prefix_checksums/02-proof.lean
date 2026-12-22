theorem main : Prog.Statement := by
  intro F _ E words hlen _
  unfold New.prefix_checksums Old.prefix_checksums
  simp only [pure_eq_ok, bind_ok_right]
  have hn : Machine.toInt (Machine.ofInt (len words) : UInt64) = len words := toInt_len (by decide) (by simp only [Machine.hi]; omega)
  rw [foldlM_running (fun (hash : UInt32) (j : UInt64) => idx .ub words (Machine.toInt j) >>= fun u => .ok ((hash ^^^ u) * 16777619)) 2166136261
    (fun (out : List UInt32) _ hash => .ok (out ++ [hash])) [] 0 _ (fun i => i + 1)]
  · simp only [ok_bind, bind_assoc]
    rw [foldlM_indices .ub words (fun (st : UInt32 × List UInt32) u => .ok ((st.1 ^^^ u) * 16777619, st.2 ++ [(st.1 ^^^ u) * 16777619])) _ 0 _ rfl hn,
      foldlM_ok, ok_bind]
  · intro i hi
    have h1 := mem_mRange hi
    exact toInt_succ_u64 (by omega)
