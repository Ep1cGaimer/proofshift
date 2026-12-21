import NightLemma.Core
/-!
# Reusable lemmas

Facts about the core language that are true for every program. Nothing here mentions a target
function. A proof can use all of them, and a run may add new ones to its own file.
-/
namespace NL

variable {α β γ δ σ τ : Type}

/-! ## Results that can fail -/

@[simp] theorem ok_bind (x : α) (f : α → Res β) : (Except.ok x >>= f) = f x := rfl
@[simp] theorem error_bind (e : Err) (f : α → Res β) : ((Except.error e : Res α) >>= f) = .error e := rfl
@[simp] theorem pure_eq_ok (x : α) : (pure x : Res α) = .ok x := rfl
@[simp] theorem map_ok (f : α → β) (x : α) : (f <$> (Except.ok x : Res α)) = .ok (f x) := rfl
@[simp] theorem map_error (f : α → β) (e : Err) : (f <$> (Except.error e : Res α)) = .error e := rfl

@[simp] theorem bind_ok_right (x : Res α) : (x >>= fun a => .ok a) = x := by cases x <;> rfl

/-- Two runs that start with the same step are equal when the rest is. -/
theorem bind_congr_right {x : Res α} {f g : α → Res β} (h : ∀ a, x = .ok a → f a = g a) : (x >>= f) = (x >>= g) := by
  cases x with
  | error e => rfl
  | ok a => exact h a rfl

@[simp] theorem thrown_ok (x : α) : thrown (.ok x : Res α) = .ok x := rfl

theorem thrown_ne_undef (r : Res α) : thrown r ≠ .error .undef := by
  cases r with
  | ok x => simp [thrown]
  | error e => cases e <;> simp [thrown]

theorem ok_ne_error (x : α) (e : Err) : (Except.ok x : Res α) ≠ .error e := nofun

/-- A bind avoids `undefined` when both parts do. -/
theorem bind_ne_undef {x : Res α} {f : α → Res β} (hx : x ≠ .error .undef) (hf : ∀ a, x = .ok a → f a ≠ .error .undef) :
    (x >>= f) ≠ .error .undef := by
  cases x with
  | error e => exact fun h => hx (by simpa using h)
  | ok a => exact hf a rfl

/-! ## Loops -/

@[simp] theorem foldlM_nil (f : σ → α → Res σ) (s : σ) : List.foldlM (m := Res) f s [] = .ok s := rfl
theorem foldlM_cons (f : σ → α → Res σ) (s : σ) (x : α) (xs : List α) :
    List.foldlM (m := Res) f s (x :: xs) = (f s x >>= fun s' => List.foldlM (m := Res) f s' xs) := by
  simp [List.foldlM_cons]

/-- Two loops over the same list are equal when every pass is. -/
theorem foldlM_congr {f g : σ → α → Res σ} (xs : List α) (s : σ) (h : ∀ s, ∀ x ∈ xs, f s x = g s x) :
    List.foldlM (m := Res) f s xs = List.foldlM (m := Res) g s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [foldlM_cons, foldlM_cons, h s x (by simp)]
    exact bind_congr_right fun a _ => ih a fun s y hy => h s y (by simp [hy])

theorem foldl_congr {f g : σ → α → σ} (xs : List α) (s : σ) (h : ∀ s, ∀ x ∈ xs, f s x = g s x) :
    xs.foldl f s = xs.foldl g s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h s x (by simp)]
    exact ih _ fun s y hy => h s y (by simp [hy])

/-- A loop whose passes never fail is an ordinary fold. -/
theorem foldlM_ok (f : σ → α → σ) (xs : List α) (s : σ) :
    List.foldlM (m := Res) (fun s x => .ok (f s x)) s xs = .ok (xs.foldl f s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => rw [foldlM_cons, ok_bind, ih, List.foldl_cons]

/--
The general tool for loops whose states differ. Give the relation `R` between the two states. When
every pass keeps it, and both fail in the same way or not at all, the two loops end the same way.
`R` can say as much as needed, for example that a new variable always equals some old expression.
-/
theorem foldlM_rel {f : σ → α → Res σ} {g : τ → α → Res τ} (R : σ → τ → Prop) (xs : List α) (s : σ) (t : τ)
    (h0 : R s t)
    (step : ∀ s t, ∀ x ∈ xs, R s t →
      (∃ s' t', f s x = .ok s' ∧ g t x = .ok t' ∧ R s' t') ∨ (∃ e, f s x = .error e ∧ g t x = .error e)) :
    (∃ s' t', List.foldlM (m := Res) f s xs = .ok s' ∧ List.foldlM (m := Res) g t xs = .ok t' ∧ R s' t') ∨
    (∃ e, List.foldlM (m := Res) f s xs = .error e ∧ List.foldlM (m := Res) g t xs = .error e) := by
  induction xs generalizing s t with
  | nil => exact .inl ⟨s, t, rfl, rfl, h0⟩
  | cons x xs ih =>
    rw [foldlM_cons, foldlM_cons]
    rcases step s t x (by simp) h0 with ⟨s', t', hs, ht, hr⟩ | ⟨e, hs, ht⟩
    · rw [hs, ht]
      exact ih s' t' hr fun s t y hy => step s t y (by simp [hy])
    · exact .inr ⟨e, by rw [hs]; rfl, by rw [ht]; rfl⟩

/-- The same for loops that cannot fail. -/
theorem foldl_rel {f : σ → α → σ} {g : τ → α → τ} (R : σ → τ → Prop) (xs : List α) (s : σ) (t : τ)
    (h0 : R s t) (step : ∀ s t, ∀ x ∈ xs, R s t → R (f s x) (g t x)) : R (xs.foldl f s) (xs.foldl g t) := by
  induction xs generalizing s t with
  | nil => exact h0
  | cons x xs ih => exact ih _ _ (step s t x (by simp) h0) fun s t y hy => step s t y (by simp [hy])

/--
One part of a loop's state, followed on its own. `p` picks the part, for example `fun s => s.2.1`,
and `g` is the loop on just that part.
-/
theorem foldl_project (p : σ → τ) {f : σ → α → σ} {g : τ → α → τ} (h : ∀ s x, p (f s x) = g (p s) x) (xs : List α) (s : σ) :
    p (xs.foldl f s) = xs.foldl g (p s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, List.foldl_cons, ih, h]

/-- The same for a loop that can fail. -/
theorem foldlM_project (p : σ → τ) {f : σ → α → Res σ} {g : τ → α → Res τ} (h : ∀ s x, p <$> f s x = g (p s) x)
    (xs : List α) (s : σ) : p <$> List.foldlM (m := Res) f s xs = List.foldlM (m := Res) g (p s) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [foldlM_cons, foldlM_cons, ← h]
    cases f s x with
    | error e => rfl
    | ok a => exact ih a

/-- Building a list by appending one item per pass is a map. -/
theorem foldl_append_map (f : α → β) (xs : List α) (acc : List β) :
    xs.foldl (fun out x => out ++ [f x]) acc = acc ++ xs.map f := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- Building a list with a test per pass is a filter and a map. -/
theorem foldl_append_filter_map (p : α → Bool) (f : α → β) (xs : List α) (acc : List β) :
    xs.foldl (fun out x => if p x = true then out ++ [f x] else out) acc = acc ++ (xs.filter p).map f := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => by_cases h : p x = true <;> simp [h, ih]

/-- A loop over a mapped list does the mapping inside each pass. -/
theorem foldl_map_list (f : σ → β → σ) (g : α → β) (xs : List α) (s : σ) :
    (xs.map g).foldl f s = xs.foldl (fun s x => f s (g x)) s := List.foldl_map

/-- A loop over a filtered list skips the passes that fail the test. -/
theorem foldl_filter_list (f : σ → α → σ) (p : α → Bool) (xs : List α) (s : σ) :
    (xs.filter p).foldl f s = xs.foldl (fun s x => if p x = true then f s x else s) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => by_cases h : p x = true <;> simp [h, ih]

/-- Two separate loops over one list are one loop that carries both states. -/
theorem foldl_pair (f : σ → α → σ) (g : τ → α → τ) (xs : List α) (s : σ) (t : τ) :
    xs.foldl (fun st x => (f st.1 x, g st.2 x)) (s, t) = (xs.foldl f s, xs.foldl g t) := by
  induction xs generalizing s t with
  | nil => rfl
  | cons x xs ih => exact ih _ _

theorem mapM_nil' (f : α → Res β) : List.mapM (m := Res) f [] = .ok [] := rfl
theorem mapM_cons' (f : α → Res β) (x : α) (xs : List α) :
    List.mapM (m := Res) f (x :: xs) = (f x >>= fun y => List.mapM (m := Res) f xs >>= fun ys => .ok (y :: ys)) := by
  simp [List.mapM_cons]

theorem mapM_congr {f g : α → Res β} (xs : List α) (h : ∀ x ∈ xs, f x = g x) :
    List.mapM (m := Res) f xs = List.mapM (m := Res) g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [mapM_cons', mapM_cons', h x (by simp), ih fun y hy => h y (by simp [hy])]

/-- Appending one result per pass, where a pass can fail, is `mapM`. -/
theorem foldlM_append_mapM (f : α → Res β) (xs : List α) (acc : List β) :
    List.foldlM (m := Res) (fun out x => f x >>= fun y => .ok (out ++ [y])) acc xs =
      (List.mapM (m := Res) f xs >>= fun ys => .ok (acc ++ ys)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [foldlM_cons, mapM_cons']
    cases f x with
    | error e => rfl
    | ok y =>
      simp only [ok_bind, ih]
      cases List.mapM (m := Res) f xs with
      | error e => rfl
      | ok ys => simp

theorem mapM_ne_undef {f : α → Res β} (xs : List α) (h : ∀ x ∈ xs, f x ≠ .error .undef) :
    List.mapM (m := Res) f xs ≠ .error .undef := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [mapM_cons']
    exact bind_ne_undef (h x (by simp)) fun y _ => bind_ne_undef (ih fun y hy => h y (by simp [hy])) fun _ _ => ok_ne_error _ _

/-! ## Lengths and positions -/

@[simp] theorem len_nil : len ([] : List α) = 0 := rfl
@[simp] theorem len_cons (x : α) (xs : List α) : len (x :: xs) = len xs + 1 := by simp [len]
@[simp] theorem len_append (xs ys : List α) : len (xs ++ ys) = len xs + len ys := by simp [len]
@[simp] theorem len_map (f : α → β) (xs : List α) : len (xs.map f) = len xs := by simp [len]
theorem len_nonneg (xs : List α) : 0 ≤ len xs := by simp [len]
theorem len_eq_zero {xs : List α} : len xs = 0 ↔ xs = [] := by simp [len]
theorem len_pos {xs : List α} : 0 < len xs ↔ xs ≠ [] := by simp [len, List.length_pos_iff]

/-- `xs[-1]` right after an append. -/
theorem pyGet_last_append (xs : List α) (x : α) : pyGet (xs ++ [x]) (-1) = .ok x := by
  have h : ((-1 : Int) + ((xs.length : Int) + 1)).toNat = xs.length := by omega
  have h' : -((xs.length : Int) + 1) ≤ -1 := by omega
  simp [pyGet, pyPos, h, h']

/-- Changing `xs[-1]` right after an append changes only the last item. -/
theorem pyModify_last_append (xs : List α) (x : α) (f : α → Res α) :
    pyModify (xs ++ [x]) (-1) f = (f x >>= fun y => .ok (xs ++ [y])) := by
  have h : ((-1 : Int) + ((xs.length : Int) + 1)).toNat = xs.length := by omega
  have h' : -((xs.length : Int) + 1) ≤ -1 := by omega
  simp [pyModify, pyPos, h, h']

theorem pyGet_nil (i : Int) : pyGet ([] : List α) i = .error .index := by
  simp only [pyGet, pyPos, List.length_nil]
  split <;> first | rfl | (split at * <;> simp_all <;> omega)

/-! ## Dictionaries -/

section Dicts
variable {κ : Type} [DecidableEq κ]

@[simp] theorem dictGet?_nil (k : κ) : dictGet? ([] : Dict κ β) k = none := rfl

@[simp] theorem dictGet?_set (d : Dict κ β) (k k' : κ) (v : β) :
    dictGet? (dictSet d k v) k' = if k = k' then some v else dictGet? d k' := by
  induction d with
  | nil => simp [dictSet, dictGet?]
  | cons p d ih =>
    obtain ⟨a, w⟩ := p
    by_cases h : a = k
    · subst h; by_cases h' : a = k' <;> simp [dictSet, dictGet?, h']
    · by_cases h' : a = k'
      · subst h'; simp [dictSet, dictGet?, h, Ne.symm h]
      · simp [dictSet, dictGet?, h, h', ih]

@[simp] theorem dictGet?_setDefault (d : Dict κ β) (k k' : κ) (v : β) :
    dictGet? (dictSetDefault d k v) k' = if k = k' then some ((dictGet? d k).getD v) else dictGet? d k' := by
  unfold dictSetDefault
  cases h : dictGet? d k with
  | none => simp
  | some w => by_cases h' : k = k' <;> simp [h'] ; subst h'; exact h

/-- `d[k] = f(d[k])` where the key exists. -/
theorem dictModify_some {d : Dict κ β} {k : κ} {v : β} (h : dictGet? d k = some v) (f : β → Res β) :
    dictModify d k f = (f v >>= fun w => .ok (dictSet d k w)) := by simp [dictModify, h]

/--
Grouping. A loop that does `groups.setdefault(key(x), []).append(value(x))` leaves, under every key,
exactly the values a filter by that key would give, in the same order.
-/
theorem group_by (key : α → κ) (value : α → β) (xs : List α) (d : Dict κ (List β)) :
    ∃ out, List.foldlM (m := Res)
        (fun d x => dictModify (dictSetDefault d (key x) []) (key x) (fun old => .ok (old ++ [value x]))) d xs = .ok out ∧
      ∀ k, (dictGet? out k).getD [] = (dictGet? d k).getD [] ++ ((xs.filter fun x => decide (key x = k)).map value) := by
  induction xs generalizing d with
  | nil => exact ⟨d, rfl, by simp⟩
  | cons x xs ih =>
    have h : dictGet? (dictSetDefault d (key x) []) (key x) = some ((dictGet? d (key x)).getD []) := by simp
    obtain ⟨out, run, same⟩ := ih (dictSet (dictSetDefault d (key x) []) (key x) ((dictGet? d (key x)).getD [] ++ [value x]))
    refine ⟨out, ?_, fun k => ?_⟩
    · rw [foldlM_cons, dictModify_some h]; exact run
    · rw [same]
      by_cases hk : key x = k
      · subst hk; simp
      · simp [hk]

end Dicts

/-! ## JavaScript's Math.min and Math.max -/

section Js
variable {F : Type} [Flt F] [JsNum F]

@[simp] theorem jsMin_pair [JsLaws F] (a b : F) : jsMin ([a] ++ [b]) = JsNum.min2 a b := by
  simp [jsMin, JsLaws.min2_inf]

@[simp] theorem jsMax_pair [JsLaws F] (a b : F) : jsMax ([a] ++ [b]) = JsNum.max2 a b := by
  simp [jsMax, JsLaws.max2_neg_inf]

theorem jsMin_eq_fold (xs : List F) : jsMin xs = xs.foldl JsNum.min2 (Flt.lit 9218868437227405312) := rfl
theorem jsMax_eq_fold (xs : List F) : jsMax xs = xs.foldl JsNum.max2 (Flt.lit 18442240474082181120) := rfl

end Js

end NL
