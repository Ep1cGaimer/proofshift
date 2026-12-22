/-!
# The shared core language

Every language adapter turns a function into definitions built from the pieces in this file.
Nothing here is specific to one program. `Exec.lean` gives the same pieces a runnable meaning, so
that the translation can be tested against the real language.
-/
namespace NL

/-- What a run can end with instead of a value. -/
inductive Err where
  /-- Division by zero (Python `ZeroDivisionError`). -/
  | zeroDiv
  /-- List index out of range (Python `IndexError`). -/
  | index
  /-- Missing dictionary key (Python `KeyError`). -/
  | key
  /-- A bad argument (Python `ValueError`, `OverflowError`), also from outside functions. -/
  | value
  /-- JavaScript read past the end and got `undefined`. The JavaScript theorem forbids this. -/
  | undef
  /-- C++ undefined behaviour, such as signed overflow. The C++ theorem only covers runs of the old code without it. -/
  | ub
  /-- Java used `null` as an object (`NullPointerException`). -/
  | null
  /-- The program never ends. -/
  | diverge
  /-- Any other exception, by the name of its class. -/
  | other (name : String)
  deriving DecidableEq, Repr

abbrev Res := Except Err

/-- An outside JavaScript function can throw, but a throw is not a read past the end of an array. -/
def thrown {α : Type} : Res α → Res α
  | .error .undef => .error .value
  | r => r

/--
64-bit floats. On purpose there are **no laws**: a proof may only use that equal inputs give equal
outputs. Float addition is not associative, so a rewrite that changes the order of additions can't
be proven, which is right, because it can change the result.
-/
class Flt (F : Type) where
  /-- A literal, by its IEEE 754 bits. -/
  lit : UInt64 → F
  ofInt : Int → F
  add : F → F → F
  sub : F → F → F
  mul : F → F → F
  /-- IEEE division. Python's zero check is added by `pyDiv`. -/
  div : F → F → F
  neg : F → F
  abs : F → F
  lt : F → F → Bool
  le : F → F → Bool
  eq : F → F → Bool
  /-- Python `a / b` on two integers, `b ≠ 0`. -/
  intDiv : Int → Int → F
  /-- A named function that always gives a float, such as `math.cos` or `Math.min`. -/
  fn : String → List F → F
  /-- A named function that gives a float or fails, such as `math.exp`, which can overflow. -/
  fnR : String → List F → Res F
  /-- A named function that gives an integer or fails, such as `math.ceil`. -/
  toInt : String → List F → Res Int
  /-- `round(x, digits)`. -/
  round : F → Int → F
  /-- Text for a float in a named format. -/
  fmt : String → F → String
  /-- Python's built-in `sum`, which since 3.12 is not the same as adding in a loop. -/
  sum : List F → F
  /-- Python `sorted` on floats. -/
  sorted : List F → List F

section Numbers
variable {F : Type} [Flt F]

/-- Python `a / b` on floats. -/
def pyDiv (a b : F) : Res F :=
  if Flt.eq b (Flt.lit 0) then .error .zeroDiv else .ok (Flt.div a b)

/-- Python `a / b` on integers. -/
def pyIntDiv (a b : Int) : Res F :=
  if b = 0 then .error .zeroDiv else .ok (Flt.intDiv a b)

/-- Python `max(a, b)` on floats: keeps `a` unless `b > a`. -/
def pyMaxF (a b : F) : F := if Flt.lt a b then b else a

/-- Python `min(a, b)` on floats: keeps `a` unless `b < a`. -/
def pyMinF (a b : F) : F := if Flt.lt b a then b else a

/-- Python `a // b`. -/
def pyFloorDiv (a b : Int) : Res Int := if b = 0 then .error .zeroDiv else .ok (Int.fdiv a b)

/-- Python `a % b`. -/
def pyMod (a b : Int) : Res Int := if b = 0 then .error .zeroDiv else .ok (Int.fmod a b)

end Numbers

/-- JavaScript's two-argument `Math.min` and `Math.max`. -/
class JsNum (F : Type) where
  min2 : F → F → F
  max2 : F → F → F

/--
The only number laws a proof may use, both exact in JavaScript for every value, `NaN` and `-0`
included: `Math.min(Infinity, x)` is `x`, and `Math.max(-Infinity, x)` is `x`.
-/
class JsLaws (F : Type) [Flt F] [JsNum F] : Prop where
  min2_inf : ∀ x : F, JsNum.min2 (Flt.lit 9218868437227405312) x = x
  max2_neg_inf : ∀ x : F, JsNum.max2 (Flt.lit 18442240474082181120) x = x

/-- `Math.min(...xs)`. -/
def jsMin {F : Type} [Flt F] [JsNum F] (xs : List F) : F :=
  xs.foldl JsNum.min2 (Flt.lit 9218868437227405312)

/-- `Math.max(...xs)`. -/
def jsMax {F : Type} [Flt F] [JsNum F] (xs : List F) : F :=
  xs.foldl JsNum.max2 (Flt.lit 18442240474082181120)

section Lists
variable {α β σ ρ : Type}

def len (xs : List α) : Int := xs.length

/-- A list position in Python, where `-1` is the last element. -/
def pyPos (n : Nat) (i : Int) : Option Nat :=
  if 0 ≤ i then (if i < n then some i.toNat else none)
  else (if -(n : Int) ≤ i then some (i + n).toNat else none)

/-- Python `xs[i]`. -/
def pyGet (xs : List α) (i : Int) : Res α :=
  match pyPos xs.length i with
  | some k => match xs[k]? with
    | some x => .ok x
    | none => .error .index
  | none => .error .index

/-- JavaScript `xs[i]`, where a missing element must be ruled out by the proof. -/
def jsGet (xs : List α) (i : Int) : Res α :=
  if 0 ≤ i then
    match xs[i.toNat]? with
    | some x => .ok x
    | none => .error .undef
  else .error .undef

/-- Changes the element at a Python position, as `xs[i] = f(xs[i])` does. -/
def pyModify (xs : List α) (i : Int) (f : α → Res α) : Res (List α) :=
  match pyPos xs.length i with
  | some k => match xs[k]? with
    | some x => do
      let y ← f x
      pure (xs.set k y)
    | none => .error .index
  | none => .error .index

/-- Where a Python slice bound falls in a list of length `n`. -/
def pyBound (n : Nat) (i : Int) : Nat :=
  if 0 ≤ i then min i.toNat n else (i + n).toNat

/-- Python `xs[a:b]`; a missing bound is `none`. -/
def pySlice (xs : List α) (a b : Option Int) : List α :=
  let lo := match a with | some i => pyBound xs.length i | none => 0
  let hi := match b with | some i => pyBound xs.length i | none => xs.length
  (xs.take hi).drop lo

/-- Python `range(a, b)`. -/
def pyRange (a b : Int) : List Int := (List.range (b - a).toNat).map (fun k : Nat => a + (k : Int))

/-- Python `range(a, b, step)`. -/
def pyRangeStep (a b step : Int) : Res (List Int) :=
  if step = 0 then .error .value
  else if 0 < step then
    .ok ((List.range ((b - a + step - 1) / step).toNat).map (fun k : Nat => a + (k : Int) * step))
  else
    .ok ((List.range ((a - b + (-step) - 1) / (-step)).toNat).map (fun k : Nat => a + (k : Int) * step))

/-- Python `enumerate(xs)`. -/
def pyEnum (xs : List α) : List (Int × α) := xs.zipIdx.map (fun p => ((p.2 : Int), p.1))

/-- Python `sum` on integers. -/
def sumInt (xs : List Int) : Int := xs.foldl (· + ·) 0

/-- Python `xs * n`. -/
def pyRepeat (xs : List α) (n : Int) : List α := (List.replicate n.toNat xs).flatten

/-- A new array or `bytearray` of `n` equal items. A negative size is an error. -/
def filled (n : Int) (x : α) : Res (List α) :=
  if 0 ≤ n then .ok (List.replicate n.toNat x) else .error .value

/-- Python `xs.pop()`: the list without its last item, and the item. -/
def pyPop (xs : List α) : Res (List α × α) :=
  match xs.getLast? with
  | some x => .ok (xs.dropLast, x)
  | none => .error .index

/-- Python `xs.pop(0)`: the list without its first item, and the item. -/
def pyPopFirst : List α → Res (List α × α)
  | [] => .error .index
  | x :: xs => .ok (xs, x)

/-- Python `xs.insert(i, x)`. -/
def pyInsert (xs : List α) (i : Int) (x : α) : List α := xs.take (pyBound xs.length i) ++ x :: xs.drop (pyBound xs.length i)

/-- Python `a ** b` on integers. A negative power gives a fraction, which no type here holds. The theorem leaves those inputs out. -/
def pyPow (a b : Int) : Res Int := if b < 0 then .error (.other "fraction") else .ok (a ^ b.toNat)

/-- Python `a << b`. -/
def pyShl (a b : Int) : Res Int := if b < 0 then .error .value else .ok (a * 2 ^ b.toNat)

/-- Python `a >> b`. -/
def pyShr (a b : Int) : Res Int := if b < 0 then .error .value else .ok (Int.fdiv a (2 ^ b.toNat))

/-- Python `any(p(x) for x in xs)` when the test can fail. It stops at the first true one. -/
def anyR (p : α → Res Bool) : List α → Res Bool
  | [] => .ok false
  | x :: xs => do
    let found ← p x
    if found then pure true else anyR p xs

/-- Python `all(p(x) for x in xs)` when the test can fail. It stops at the first false one. -/
def allR (p : α → Res Bool) : List α → Res Bool
  | [] => .ok true
  | x :: xs => do
    let holds ← p x
    if holds then allR p xs else pure false

/-- Python `sorted` on integers. -/
def sortedInts (xs : List Int) : List Int := xs.mergeSort (fun a b => decide (a ≤ b))

/-- Python `sorted` on strings, by code point. -/
def sortedStr (xs : List String) : List String := xs.mergeSort (fun a b => decide (a ≤ b))

/-- Python `max(xs)` on integers. -/
def pyMaxInts : List Int → Res Int
  | [] => .error .value
  | x :: xs => .ok (xs.foldl max x)

/-- Python `min(xs)` on integers. -/
def pyMinInts : List Int → Res Int
  | [] => .error .value
  | x :: xs => .ok (xs.foldl min x)

/-- How one pass of a loop with `break` or `return` ends. -/
inductive Step (σ ρ : Type) where
  | next (s : σ)
  | stop (s : σ)
  | ret (r : ρ)

/-- A loop that can stop early: `inl` holds the state after it, `inr` a value returned from inside. -/
def loopStep (f : σ → α → Res (Step σ ρ)) : σ → List α → Res (σ ⊕ ρ)
  | s, [] => .ok (.inl s)
  | s, x :: xs =>
    match f s x with
    | .ok (.next s') => loopStep f s' xs
    | .ok (.stop s') => .ok (.inl s')
    | .ok (.ret r) => .ok (.inr r)
    | .error e => .error e

/-- A filter whose test can fail. -/
def filterR (p : α → Res Bool) : List α → Res (List α)
  | [] => .ok []
  | x :: xs => do
    let keep ← p x
    let rest ← filterR p xs
    pure (if keep then x :: rest else rest)

end Lists

section Dicts
variable {κ β : Type} [DecidableEq κ]

/-- A dictionary as its pairs in insertion order, which is the order Python and JavaScript's `Map` keep. -/
abbrev Dict (κ β : Type) := List (κ × β)

def dictGet? : Dict κ β → κ → Option β
  | [], _ => none
  | (k', v) :: d, k => if k' = k then some v else dictGet? d k

/-- `d[k] = v`: replaces in place, or adds at the end. -/
def dictSet : Dict κ β → κ → β → Dict κ β
  | [], k, v => [(k, v)]
  | (k', w) :: d, k, v => if k' = k then (k', v) :: d else (k', w) :: dictSet d k v

def dictHas (d : Dict κ β) (k : κ) : Bool := (dictGet? d k).isSome

/-- Python `d[k]`. -/
def dictGet (d : Dict κ β) (k : κ) : Res β :=
  match dictGet? d k with
  | some v => .ok v
  | none => .error .key

/-- `d[k] = f(d[k])`. -/
def dictModify (d : Dict κ β) (k : κ) (f : β → Res β) : Res (Dict κ β) :=
  match dictGet? d k with
  | some v => do
    let w ← f v
    pure (dictSet d k w)
  | none => .error .key

/-- `d.setdefault(k, v)`, as a change to the dictionary. -/
def dictSetDefault (d : Dict κ β) (k : κ) (v : β) : Dict κ β :=
  match dictGet? d k with
  | some _ => d
  | none => dictSet d k v

/-- A dictionary from pairs, later pairs winning, as a comprehension builds it. -/
def dictOf (pairs : List (κ × β)) : Dict κ β :=
  pairs.foldl (fun d p => dictSet d p.1 p.2) []

end Dicts

end NL
