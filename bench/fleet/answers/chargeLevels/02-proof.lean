theorem main : Prog.Statement := by
  intro F _ E change start hlen
  unfold New.chargeLevels Old.chargeLevels
  simp only [pure_eq_ok, bind_ok_right]
  apply bind_congr_right
  intro out _
  have hn : Machine.toInt (Machine.ofInt (len change) : Int32) = len change := toInt_len (by decide) hlen
  have hz : Machine.toInt (0 : Int32) = 0 := rfl
  rw [foldlM_running (fun (level : Int32) j => idx .index change (Machine.toInt j) >>= fun u => .ok (max 0 (min 1000 (level + u)))) start
    (fun (out : List Int32) i level => idxModify .index out (Machine.toInt i) (fun _ => .ok level)) out 0 _ (fun i => i + 1)]
  · congr 1
    apply foldlM_congr
    intro s i _
    cases idx .index change (Machine.toInt i) with
    | error e => rfl
    | ok u => rfl
  · intro i hi
    have h1 := mem_mRange hi
    have h2 := Machine.le_hi (Machine.ofInt (len change) : Int32)
    simp only [Machine.hi] at h2
    exact toInt_succ_i32 (by omega)
