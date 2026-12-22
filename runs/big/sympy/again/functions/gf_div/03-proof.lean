theorem slice_all {α : Type} (xs : List α) : pySlice xs none none = xs := by simp [pySlice]

theorem foldlM_map' {α β σ : Type} (g : σ → β → Res σ) (f : α → β) (xs : List α) (s : σ) :
    List.foldlM (m := Res) g s (xs.map f) = List.foldlM (m := Res) (fun s x => g s (f x)) s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, foldlM_cons, foldlM_cons]
    exact bind_congr_right fun a _ => ih a

theorem bind_assoc' {α β γ : Type} (x : Res α) (f : α → Res β) (g : β → Res γ) :
    ((x >>= f) >>= g) = (x >>= fun a => f a >>= g) := by cases x <;> rfl

theorem foldlM_app {α σ : Type} (g : σ → α → Res σ) (xs ys : List α) (s : σ) :
    List.foldlM (m := Res) g s (xs ++ ys) = (List.foldlM (m := Res) g s xs >>= fun s => List.foldlM (m := Res) g s ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, foldlM_cons, foldlM_cons, bind_assoc']
    exact bind_congr_right fun a _ => ih a

theorem range_shift (a b d : Int) : pyRange (a + d) (b + d) = (pyRange a b).map (fun j => j + d) := by
  have h : (b + d - (a + d)).toNat = (b - a).toNat := by omega
  unfold pyRange
  rw [h, List.map_map]
  congr 1
  funext k
  show a + d + (k : Int) = a + (k : Int) + d
  omega

theorem range_split (a b c : Int) (h1 : a ≤ b) (h2 : b ≤ c) : pyRange a c = pyRange a b ++ pyRange b c := by
  have h : (c - a).toNat = (b - a).toNat + (c - b).toNat := by omega
  unfold pyRange
  rw [h, List.range_add, List.map_append, List.map_map]
  congr 2
  funext k
  show a + (((b - a).toNat + k : Nat) : Int) = b + (k : Int)
  omega

theorem mem_range {a b i : Int} (h : i ∈ pyRange a b) : a ≤ i ∧ i < b := by
  simp only [pyRange, List.mem_map, List.mem_range] at h
  obtain ⟨k, hk, rfl⟩ := h
  omega

def innO (h g : List Int) (dg i c lo hi : Int) : Res Int :=
  List.foldlM (m := Res) (fun c j => pyGet h (i + j - dg) >>= fun a => pyGet g (dg - j) >>= fun b => .ok (c - a * b)) c (pyRange lo hi)

def innN (h g : List Int) (i c lo hi : Int) : Res Int :=
  List.foldlM (m := Res) (fun c j => pyGet h j >>= fun a => pyGet g (i - j) >>= fun b => .ok (c - a * b)) c (pyRange lo hi)

theorem inner_eq (h g : List Int) (dg i c lo hi lo' hi' : Int) (e1 : lo' = lo + (i - dg)) (e2 : hi' = hi + (i - dg)) :
    innN h g i c lo' hi' = innO h g dg i c lo hi := by
  unfold innN innO
  rw [e1, e2, range_shift, foldlM_map']
  apply foldlM_congr
  intro c j _
  have h1 : j + (i - dg) = i + j - dg := by omega
  have h2 : i - (i + j - dg) = dg - j := by omega
  simp only [h1, h2]

def bO (g : List Int) (df dg inv p : Int) (h : List Int) (i : Int) : Res (List Int) :=
  pyGet h i >>= fun c => innO h g dg i c (max 0 (dg - i)) (min (df - i) (dg - 1) + 1) >>= fun c =>
    pyMod (if i ≤ df - dg then c * inv else c) p >>= fun v => pyModify h i (fun _ => .ok v)

def bN1 (g : List Int) (dg inv p : Int) (h : List Int) (i : Int) : Res (List Int) :=
  pyGet h i >>= fun c => innN h g i c (if dg < i then i - dg else 0) i >>= fun c =>
    pyMod (c * inv) p >>= fun v => pyModify h i (fun _ => .ok v)

def bN2 (g : List Int) (dq dg p : Int) (h : List Int) (i : Int) : Res (List Int) :=
  pyGet h i >>= fun c => innN h g i c (if dg < i then i - dg else 0) (dq + 1) >>= fun c =>
    pyMod c p >>= fun v => pyModify h i (fun _ => .ok v)

theorem lo_eq (dg i : Int) : (if dg < i then i - dg else 0) = max 0 (dg - i) + (i - dg) := by
  split <;> omega

theorem pass1 (g : List Int) (df dg inv p : Int) (h : List Int) (i : Int) (h2 : i ≤ df - dg) :
    bN1 g dg inv p h i = bO g df dg inv p h i := by
  unfold bN1 bO
  apply bind_congr_right
  intro c _
  rw [inner_eq h g dg i c _ _ _ _ (lo_eq dg i) (show i = min (df - i) (dg - 1) + 1 + (i - dg) by omega)]
  simp only [if_pos h2]

theorem pass2 (g : List Int) (df dg inv p : Int) (h : List Int) (i : Int) (h2 : df - dg + 1 ≤ i) :
    bN2 g (df - dg) dg p h i = bO g df dg inv p h i := by
  have h3 : ¬ i ≤ df - dg := by omega
  unfold bN2 bO
  apply bind_congr_right
  intro c _
  rw [inner_eq h g dg i c _ _ _ _ (lo_eq dg i) (show df - dg + 1 = min (df - i) (dg - 1) + 1 + (i - dg) by omega)]
  simp only [if_neg h3]

theorem loops (f g : List Int) (df dg inv p : Int) (h0 : 0 ≤ dg) (h : dg ≤ df) :
    List.foldlM (m := Res) (bO g df dg inv p) f (pyRange 0 (df + 1)) =
      (List.foldlM (m := Res) (bN1 g dg inv p) f (pyRange 0 (df - dg + 1)) >>= fun h =>
        List.foldlM (m := Res) (bN2 g (df - dg) dg p) h (pyRange (df - dg + 1) (df + 1))) := by
  rw [range_split 0 (df - dg + 1) (df + 1) (by omega) (by omega), foldlM_app]
  rw [foldlM_congr (f := bN1 g dg inv p) (g := bO g df dg inv p) _ f (fun s x hx =>
    pass1 g df dg inv p s x (by have := mem_range hx; omega))]
  apply bind_congr_right
  intro a _
  exact (foldlM_congr _ _ (fun s x hx => pass2 g df dg inv p s x (mem_range hx).1)).symm

theorem main : Prog.Statement := by
  intro F _ E f g p K
  unfold New.gf_div Old.gf_div
  simp only [pure_eq_ok, bind_ok_right, Old.gf_degree, slice_all]
  by_cases hg : len g = 0
  · simp [hg]
  have pg := len_nonneg g
  rw [if_neg (not_not_intro hg), if_neg (not_not_intro hg)]
  by_cases hd : len f - 1 < len g - 1
  · have hd' := eq_true hd
    simp only [hd', if_true]
  · have hd' := eq_false hd
    simp only [hd', if_false]
    apply bind_congr_right
    intro u _
    apply bind_congr_right
    intro inv _
    change (List.foldlM (m := Res) (bN1 g (len g - 1) inv p) f (pyRange 0 (len f - 1 - (len g - 1) + 1)) >>= fun h =>
        List.foldlM (m := Res) (bN2 g (len f - 1 - (len g - 1)) (len g - 1) p) h (pyRange (len f - 1 - (len g - 1) + 1) (len f - 1 + 1)) >>= _) =
      (List.foldlM (m := Res) (bO g (len f - 1) (len g - 1) inv p) f (pyRange 0 (len f - 1 + 1)) >>= _)
    rw [loops f g (len f - 1) (len g - 1) inv p (by omega) (by omega), bind_assoc']
