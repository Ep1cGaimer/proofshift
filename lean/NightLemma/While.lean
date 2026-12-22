import NightLemma.Lemmas
/-!
# While loops and recursion

Python functions may never end, and Lean functions always do. So a loop is taken pass by pass, and one that never stops gives the
special failure `diverge`. A proof that two versions are equal then also says that they end on the same inputs.
-/
namespace NL
variable {α β σ τ ρ : Type}

/-- At most `n` passes of a `while` loop: `none` when it needs more. -/
def whileRun (f : σ → Res (Step σ ρ)) : Nat → σ → Option (Res (σ ⊕ ρ))
  | 0, _ => none
  | n + 1, s =>
    match f s with
    | .ok (.next s') => whileRun f n s'
    | .ok (.stop s') => some (.ok (.inl s'))
    | .ok (.ret r) => some (.ok (.inr r))
    | .error e => some (.error e)

/-- How the tests run a `while` loop. No proof depends on it. -/
partial def whileExec [Inhabited (Res (σ ⊕ ρ))] (f : σ → Res (Step σ ρ)) (s : σ) : Res (σ ⊕ ρ) :=
  match f s with
  | .ok (.next s') => whileExec f s'
  | .ok (.stop s') => .ok (.inl s')
  | .ok (.ret r) => .ok (.inr r)
  | .error e => .error e

def whileExec' (f : σ → Res (Step σ ρ)) (s : σ) : Res (σ ⊕ ρ) := @whileExec σ ρ ⟨.error .diverge⟩ f s

open Classical in
/-- A `while` loop. One that never ends gives `.error .diverge`, so the theorem also says that both versions end on the same inputs. -/
@[implemented_by whileExec'] def whileStep (f : σ → Res (Step σ ρ)) (s : σ) : Res (σ ⊕ ρ) :=
  if h : ∃ n r, whileRun f n s = some r then Classical.choose (Classical.choose_spec h) else .error .diverge

theorem whileRun_succ {f : σ → Res (Step σ ρ)} {n : Nat} {s : σ} {r : Res (σ ⊕ ρ)} (h : whileRun f n s = some r) : whileRun f (n + 1) s = some r := by
  induction n generalizing s with
  | zero => simp [whileRun] at h
  | succ n ih =>
    rw [whileRun] at h ⊢
    split at h <;> simp_all

theorem whileRun_mono {f : σ → Res (Step σ ρ)} {n m : Nat} {s : σ} {r : Res (σ ⊕ ρ)} (h : whileRun f n s = some r) (le : n ≤ m) : whileRun f m s = some r := by
  induction le with
  | refl => exact h
  | step _ ih => exact whileRun_succ ih

theorem whileStep_of_run {f : σ → Res (Step σ ρ)} {n : Nat} {s : σ} {r : Res (σ ⊕ ρ)} (h : whileRun f n s = some r) : whileStep f s = r := by
  have ex : ∃ n r, whileRun f n s = some r := ⟨n, r, h⟩
  rw [whileStep, dite_eq_left ex]
  have a := whileRun_mono (Classical.choose_spec (Classical.choose_spec ex)) (Nat.le_max_left (Classical.choose ex) n)
  have b := whileRun_mono h (Nat.le_max_right (Classical.choose ex) n)
  rw [a] at b
  exact Option.some.inj b

theorem whileStep_diverge {f : σ → Res (Step σ ρ)} {s : σ} (h : ∀ n, whileRun f n s = none) : whileStep f s = .error .diverge := by
  rw [whileStep, dite_eq_right]
  rintro ⟨n, r, hr⟩
  rw [h n] at hr
  exact nomatch hr

/-- One pass of a `while` loop, then the rest. -/
theorem whileStep_unfold (f : σ → Res (Step σ ρ)) (s : σ) :
    whileStep f s = match f s with
      | .ok (.next s') => whileStep f s'
      | .ok (.stop s') => .ok (.inl s')
      | .ok (.ret r) => .ok (.inr r)
      | .error e => .error e := by
  cases h : f s with
  | error e => exact whileStep_of_run (n := 1) (by simp [whileRun, h])
  | ok st =>
    cases st with
    | stop s' => exact whileStep_of_run (n := 1) (by simp [whileRun, h])
    | ret r => exact whileStep_of_run (n := 1) (by simp [whileRun, h])
    | next s' =>
      by_cases ex : ∃ n r, whileRun f n s' = some r
      · obtain ⟨n, r, hr⟩ := ex
        show whileStep f s = whileStep f s'
        rw [whileStep_of_run hr]
        exact whileStep_of_run (n := n + 1) (by simp [whileRun, h, hr])
      · have none' : ∀ n, whileRun f n s' = none := fun n => by
          cases hr : whileRun f n s' with
          | none => rfl
          | some r => exact absurd ⟨n, r, hr⟩ ex
        show whileStep f s = whileStep f s'
        rw [whileStep_diverge none']
        refine whileStep_diverge fun n => ?_
        cases n with
        | zero => rfl
        | succ n => simp [whileRun, h, none']

/-- Two `while` loops with equal passes are equal. -/
theorem whileStep_congr {f g : σ → Res (Step σ ρ)} (h : ∀ s, f s = g s) (s : σ) : whileStep f s = whileStep g s := by
  rw [funext h]

/-- How the passes of two loops with different states must match. -/
inductive Match (R : σ → τ → Prop) (Q : σ → τ → Prop) (P : ρ → ρ → Prop) : Res (Step σ ρ) → Res (Step τ ρ) → Prop where
  | next {s t} : R s t → Match R Q P (.ok (.next s)) (.ok (.next t))
  | stop {s t} : Q s t → Match R Q P (.ok (.stop s)) (.ok (.stop t))
  | ret {a b} : P a b → Match R Q P (.ok (.ret a)) (.ok (.ret b))
  | error {e} : Match R Q P (.error e) (.error e)

/--
The general tool for `while` loops whose states differ. `R` holds between the states before every pass, `Q` between the final ones.
Both loops then stop with states related by `Q`, return the same value, fail in the same way, or both never end.
-/
theorem whileStep_rel {f : σ → Res (Step σ ρ)} {g : τ → Res (Step τ ρ)} (R Q : σ → τ → Prop) (s : σ) (t : τ) (h0 : R s t)
    (step : ∀ s t, R s t → Match R Q Eq (f s) (g t)) :
    (∃ s' t', whileStep f s = .ok (.inl s') ∧ whileStep g t = .ok (.inl t') ∧ Q s' t') ∨
    (∃ r, whileStep f s = .ok (.inr r) ∧ whileStep g t = .ok (.inr r)) ∨
    (∃ e, whileStep f s = .error e ∧ whileStep g t = .error e) := by
  have run : ∀ n s t, R s t → (whileRun f n s = none ∧ whileRun g n t = none) ∨
      (∃ s' t', whileRun f n s = some (.ok (.inl s')) ∧ whileRun g n t = some (.ok (.inl t')) ∧ Q s' t') ∨
      (∃ r, whileRun f n s = some (.ok (.inr r)) ∧ whileRun g n t = some (.ok (.inr r))) ∨
      (∃ e, whileRun f n s = some (.error e) ∧ whileRun g n t = some (.error e)) := by
    intro n
    induction n with
    | zero => exact fun _ _ _ => .inl ⟨rfl, rfl⟩
    | succ n ih =>
      intro s t h
      have m := step s t h
      simp only [whileRun]
      generalize f s = a at m
      generalize g t = b at m
      cases m with
      | next h' => exact ih _ _ h'
      | stop h' => exact .inr (.inl ⟨_, _, rfl, rfl, h'⟩)
      | ret h' => cases h'; exact .inr (.inr (.inl ⟨_, rfl, rfl⟩))
      | error => exact .inr (.inr (.inr ⟨_, rfl, rfl⟩))
  by_cases ex : ∀ n, whileRun f n s = none
  · have ex' : ∀ n, whileRun g n t = none := fun n => by
      rcases run n s t h0 with ⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
      · exact h
      all_goals rw [ex n] at h; exact nomatch h
    exact .inr (.inr ⟨.diverge, whileStep_diverge ex, whileStep_diverge ex'⟩)
  · obtain ⟨n, hn⟩ := Classical.not_forall.mp ex
    rcases run n s t h0 with ⟨h, _⟩ | ⟨s', t', h, h', q⟩ | ⟨r, h, h'⟩ | ⟨e, h, h'⟩
    · exact absurd h hn
    · exact .inl ⟨s', t', whileStep_of_run h, whileStep_of_run h', q⟩
    · exact .inr (.inl ⟨r, whileStep_of_run h, whileStep_of_run h'⟩)
    · exact .inr (.inr ⟨e, whileStep_of_run h, whileStep_of_run h'⟩)

/-- `n` levels of a function that calls itself. A call below the last level gives `.error .diverge`. -/
def recRun (F : (α → Res β) → α → Res β) : Nat → α → Res β
  | 0, _ => .error .diverge
  | n + 1, a => F (recRun F n) a

partial def recExec [Inhabited (Res β)] (F : (α → Res β) → α → Res β) (a : α) : Res β := F (recExec F) a
def recExec' (F : (α → Res β) → α → Res β) (a : α) : Res β := @recExec α β ⟨.error .diverge⟩ F a

open Classical in
/-- A function that calls itself: what it gives once enough levels are allowed, or `.error .diverge`. -/
@[implemented_by recExec'] def recur (F : (α → Res β) → α → Res β) (a : α) : Res β :=
  if h : ∃ n, recRun F n a ≠ .error .diverge then recRun F (Classical.choose h) a else .error .diverge

/-- Two functions that call themselves are equal when their bodies are, whatever the inner calls give. -/
theorem recur_congr {F G : (α → Res β) → α → Res β} (h : ∀ self a, F self a = G self a) (a : α) : recur F a = recur G a := by
  rw [show F = G from funext fun self => funext fun a => h self a]

end NL
