import NightLemma.Core
/-!
# Raw bytes and the bits of Python's whole numbers

Python's `bytes` and `bytearray` are both a `List UInt8` here. Reading an item gives a whole number, and
storing one fails with a `ValueError` unless it lies between 0 and 255.
-/
namespace NL

/-- The whole number that Python gives for one byte. -/
def byteInt (b : UInt8) : Int := (b.toNat : Int)

/-- A whole number stored as a byte. -/
def toByte (z : Int) : Res UInt8 := if 0 ≤ z ∧ z < 256 then .ok (UInt8.ofNat z.toNat) else .error .value

/-- Python `a & b`. A negative number acts as if it had endless ones in front. -/
def pyAnd : Int → Int → Int
  | .ofNat a, .ofNat b => ((a &&& b : Nat) : Int)
  | .ofNat a, .negSucc b => ((a ^^^ (a &&& b) : Nat) : Int)
  | .negSucc a, .ofNat b => ((b ^^^ (b &&& a) : Nat) : Int)
  | .negSucc a, .negSucc b => .negSucc (a ||| b)

/-- Python `a | b`. -/
def pyOr : Int → Int → Int
  | .ofNat a, .ofNat b => ((a ||| b : Nat) : Int)
  | .ofNat a, .negSucc b => .negSucc (b ^^^ (b &&& a))
  | .negSucc a, .ofNat b => .negSucc (a ^^^ (a &&& b))
  | .negSucc a, .negSucc b => .negSucc (a &&& b)

/-- Python `a ^ b`. -/
def pyXor : Int → Int → Int
  | .ofNat a, .ofNat b => ((a ^^^ b : Nat) : Int)
  | .ofNat a, .negSucc b => .negSucc (a ^^^ b)
  | .negSucc a, .ofNat b => .negSucc (a ^^^ b)
  | .negSucc a, .negSucc b => ((a ^^^ b : Nat) : Int)

/-- Python `data.translate(table)`. -/
def pyTranslate (data table : List UInt8) : Res (List UInt8) :=
  if table.length = 256 then .ok (data.map fun b => table[b.toNat]?.getD 0) else .error .value

section Slices
variable {α : Type}

/-- Every `step`-th item, starting with the first. -/
def every (step : Nat) (xs : List α) : List α :=
  (xs.zipIdx.filter fun p => p.2 % step == 0).map Prod.fst

/-- Python `xs[a:b:step]` with a step above 0. -/
def pySliceStep (xs : List α) (a b : Option Int) (step : Int) : List α := every step.toNat (pySlice xs a b)

/-- Where the slice `a:b` starts and ends in a list of length `n`. -/
def pyStart (n : Nat) (a : Option Int) : Nat := match a with | some i => pyBound n i | none => 0
def pyStop (n : Nat) (b : Option Int) : Nat := match b with | some i => pyBound n i | none => n

/-- Python `xs[a:b] = ys`: the items of the slice go and `ys` comes in, whatever the lengths. -/
def pySliceSet (xs : List α) (a b : Option Int) (ys : List α) : List α :=
  xs.take (pyStart xs.length a) ++ ys ++ xs.drop (max (pyStart xs.length a) (pyStop xs.length b))

/-- Whether position `i` belongs to the slice `lo:hi:step`. -/
def onStep (lo hi step i : Nat) : Bool := decide (lo ≤ i ∧ i < hi ∧ (i - lo) % step = 0)

/-- Python `xs[a:b:step] = ys` with a step above 1: the lengths must fit. -/
def pySetStep (xs : List α) (a b : Option Int) (step : Int) (ys : List α) : Res (List α) :=
  let lo := pyStart xs.length a
  let hi := pyStop xs.length b
  if ys.length = (hi - lo + step.toNat - 1) / step.toNat then
    .ok (xs.zipIdx.map fun p => if onStep lo hi step.toNat p.2 then ys[(p.2 - lo) / step.toNat]?.getD p.1 else p.1)
  else .error .value

/-- The same on a `bytearray`, where assigning nothing deletes the items. -/
def pySetStepBytes (xs : List UInt8) (a b : Option Int) (step : Int) (ys : List UInt8) : Res (List UInt8) :=
  if ys = [] then
    .ok ((xs.zipIdx.filter fun p => !onStep (pyStart xs.length a) (pyStop xs.length b) step.toNat p.2).map Prod.fst)
  else pySetStep xs a b step ys

/-- One end of a slice with a negative step. Such a slice starts at the last item, and -1 stands for the place in front of the first. -/
def pyBack (n : Nat) (e : Option Int) (open_end : Int) : Int :=
  match e with
  | none => open_end
  | some i => if i < 0 then max (i + n) (-1) else min i ((n : Int) - 1)

/-- Whether position `i` belongs to a slice that goes down from `hi` in steps of `step` and stops above `lo`. -/
def onBack (hi lo : Int) (step i : Nat) : Bool := decide (lo < (i : Int) ∧ (i : Int) ≤ hi ∧ (hi - i).toNat % step = 0)

/-- Python `xs[a:b:-step] = ys` on a `bytearray`. -/
def pySetBackBytes (xs : List UInt8) (a b : Option Int) (step : Nat) (ys : List UInt8) : Res (List UInt8) :=
  let hi := pyBack xs.length a ((xs.length : Int) - 1)
  let lo := pyBack xs.length b (-1)
  if ys = [] then .ok ((xs.zipIdx.filter fun p => !onBack hi lo step p.2).map Prod.fst)
  else if ys.length = ((hi - lo).toNat + step - 1) / step then
    .ok (xs.zipIdx.map fun p => if onBack hi lo step p.2 then ys[(hi - p.2).toNat / step]?.getD p.1 else p.1)
  else .error .value

/-- Python `xs[a:b:step] = ys` on a `bytearray`, whatever number the step is. -/
def pySetAnyStepBytes (xs : List UInt8) (a b : Option Int) (step : Int) (ys : List UInt8) : Res (List UInt8) :=
  if step = 0 then .error .value
  else if step = 1 then .ok (pySliceSet xs a b ys)
  else if 0 < step then pySetStepBytes xs a b step ys
  else pySetBackBytes xs a b (-step).toNat ys

end Slices

end NL
