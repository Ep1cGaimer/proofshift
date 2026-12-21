variable {F : Type} [Flt F]

def Q (s e : F × F) (r : F) : F × F :=
  (Flt.add s.1 (Flt.mul (Flt.sub e.1 s.1) r), Flt.add s.2 (Flt.mul (Flt.sub e.2 s.2) r))

def wk (p : F × F) : String := Flt.fmt "py:" p.2 ++ (" " ++ Flt.fmt "py:" p.1)
def ky (p : F × F) : String := Flt.fmt "py:.6f" p.1 ++ ("," ++ Flt.fmt "py:.6f" p.2)

abbrev NSt (F : Type) := F × List (Piece F) × Int × (F × F) × String × String

def newInner (E : Ext F) (s e : F × F) (n : Int) (st : NSt F) (i : Int) : Res (NSt F) :=
  pyIntDiv (i + 1) n >>= fun r =>
  E.polyline_encode [st.2.2.2.1, Q s e r] >>= fun c =>
  pure (r, st.2.1 ++ [{ ordinal := st.2.2.1, points := [st.2.2.2.1, Q s e r], wkt := "SRID=4326;LINESTRING(" ++ (st.2.2.2.2.1 ++ ("," ++ (wk (Q s e r) ++ ")"))), encoded_polyline := c, segment_hash := E.sha256_hex (String.intercalate "|" (sortedStr [st.2.2.2.2.2, ky (Q s e r)])) }], st.2.2.1 + 1, Q s e r, wk (Q s e r), ky (Q s e r))

def oldInner (E : Ext F) (s e : F × F) (n : Int) (st : List (Piece F) × Int) (i : Int) : Res (List (Piece F) × Int) :=
  pyIntDiv i n >>= fun r0 =>
  pyIntDiv (i + 1) n >>= fun r =>
  E.polyline_encode [Q s e r0, Q s e r] >>= fun c =>
  pure (st.1 ++ [{ ordinal := st.2, points := [Q s e r0, Q s e r], wkt := "SRID=4326;LINESTRING(" ++ (Flt.fmt "py:" (Q s e r0).2 ++ (" " ++ (Flt.fmt "py:" (Q s e r0).1 ++ ("," ++ (Flt.fmt "py:" (Q s e r).2 ++ (" " ++ (Flt.fmt "py:" (Q s e r).1 ++ ")"))))))), encoded_polyline := c, segment_hash := E.sha256_hex (String.intercalate "|" (sortedStr [ky (Q s e r0), ky (Q s e r)])) }], st.2 + 1)

theorem wkt_eq (a b : F × F) : wk a ++ ("," ++ (wk b ++ ")")) =
    Flt.fmt "py:" a.2 ++ (" " ++ (Flt.fmt "py:" a.1 ++ ("," ++ (Flt.fmt "py:" b.2 ++ (" " ++ (Flt.fmt "py:" b.1 ++ ")")))))) := by
  simp only [wk, String.append_assoc]

theorem idiv (i n : Int) (h : n ≠ 0) : (pyIntDiv i n : Res F) = .ok (Flt.intDiv i n) := by
  simp [pyIntDiv, h]

theorem inner_aux (E : Ext F) (s e : F × F) (n : Int) (h : n ≠ 0) (m : Nat) : ∀ (j : Nat) (r : F) (ps : List (Piece F)) (o : Int),
    (List.foldlM (m := Res) (newInner E s e n) (r, ps, o, Q s e (Flt.intDiv (j : Int) n), wk (Q s e (Flt.intDiv (j : Int) n)), ky (Q s e (Flt.intDiv (j : Int) n)))
      ((List.range' j m).map (fun k : Nat => (k : Int))) >>= fun st => .ok (st.2.1, st.2.2.1)) =
    List.foldlM (m := Res) (oldInner E s e n) (ps, o) ((List.range' j m).map (fun k : Nat => (k : Int))) := by
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    intro j r ps o
    rw [List.range'_succ, List.map_cons, foldlM_cons, foldlM_cons]
    simp only [newInner, oldInner, idiv _ _ h, ok_bind, wkt_eq]
    cases E.polyline_encode [Q s e (Flt.intDiv (j : Int) n), Q s e (Flt.intDiv ((j : Int) + 1) n)] with
    | error er => rfl
    | ok c => exact ih (j + 1) _ _ _

theorem inner_eq (E : Ext F) (s e : F × F) (n : Int) (h : n ≠ 0) (ps : List (Piece F)) (o : Int) :
    (pyIntDiv 0 n >>= fun r => List.foldlM (m := Res) (newInner E s e n) (r, ps, o, Q s e r, wk (Q s e r), ky (Q s e r)) (pyRange 0 n) >>= fun st => pure (st.2.1, st.2.2.1)) =
    (List.foldlM (m := Res) (oldInner E s e n) (ps, o) (pyRange 0 n) >>= fun st => pure (st.1, st.2)) := by
  have e1 : pyRange 0 n = (List.range' 0 n.toNat).map (fun k : Nat => (k : Int)) := by
    simp [pyRange, List.range_eq_range']
  rw [idiv _ _ h, ok_bind, e1]
  exact (inner_aux E s e n h n.toNat 0 _ ps o).trans (bind_ok_right _).symm

theorem main : Prog.Statement := by
  intro F _ E encoded tm
  unfold New.route_pieces Old.route_pieces
  refine bind_congr_right fun points _ => ?_
  dsimp only
  refine congrArg (fun x : Res (List (Piece F) × Int) => x >>= fun st => pure st.1) ?_
  apply foldlM_congr
  intro st p _
  refine bind_congr_right fun d _ => ?_
  refine bind_congr_right fun q _ => ?_
  refine bind_congr_right fun c _ => ?_
  exact inner_eq E p.1 p.2 (max 1 c) (by omega) st.1 st.2
