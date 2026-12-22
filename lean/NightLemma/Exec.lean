import NightLemma.Machine
import NightLemma.Bytes
/-!
# A runnable meaning for the core language

Used only to test the adapters. Lean's compiled `Float` does the arithmetic, and a table of
recorded calls answers for everything the proofs treat as unknown. No proof depends on this file.
-/
namespace NL

/-- An exact text form, with floats by their bits. -/
class Ser (α : Type) where
  ser : α → String

export Ser (ser)

def serFloat (x : Float) : String := if x.isNaN then "f:nan" else s!"f:{x.toBits.toNat}"

instance : Ser Float := ⟨serFloat⟩
instance : Ser Unit := ⟨fun _ => "u"⟩
instance : Ser Int := ⟨fun i => s!"i:{i}"⟩
instance : Ser Int32 := ⟨fun i => s!"i:{i.toInt}"⟩
instance : Ser Int64 := ⟨fun i => s!"i:{i.toInt}"⟩
instance : Ser UInt32 := ⟨fun i => s!"i:{i.toNat}"⟩
instance : Ser UInt8 := ⟨fun i => s!"i:{i.toNat}"⟩
instance : Ser UInt64 := ⟨fun i => s!"i:{i.toNat}"⟩
instance : Ser Bool := ⟨fun b => if b then "b:1" else "b:0"⟩
instance : Ser String := ⟨fun s => "s:" ++ toString s.utf8ByteSize ++ ":" ++ s⟩
instance [Ser α] [Ser β] : Ser (α × β) := ⟨fun p => "(" ++ ser p.1 ++ "," ++ ser p.2 ++ ")"⟩
instance [Ser α] : Ser (Option α) := ⟨fun | some x => "S" ++ ser x | none => "N"⟩
instance [Ser α] : Ser (List α) := ⟨fun xs => "[" ++ String.intercalate "," (xs.map ser) ++ "]"⟩

def errName : Err → String
  | .zeroDiv => "zeroDiv"
  | .index => "index"
  | .key => "key"
  | .value => "value"
  | .undef => "undef"
  | .ub => "ub"
  | .null => "null"
  | .diverge => "diverge"
  | .other name => "other:" ++ name

instance [Ser α] : Ser (Res α) := ⟨fun | .ok x => ser x | .error e => "E:" ++ errName e⟩

instance : Inhabited (Res α) := ⟨.error .value⟩

/-- Recorded answers: the call as text, then the answer. -/
abbrev Table (α : Type) := List (String × α)

def Table.find [Inhabited α] (t : Table α) (call : String) : α :=
  match t.find? (fun r => r.1 == call) with
  | some r => r.2
  | none => dbgTrace ("MISSING " ++ call) (fun _ => default)

/-- Floats for a test run. The tables answer for named functions, rounding, text, sums and sorting. -/
@[reducible] def execFlt (fs : Table Float) (is : Table (Res Int)) (ss : Table String)
    (ls : Table (List Float)) (fr : Table (Res Float)) : Flt Float where
  lit b := Float.ofBits b
  ofInt i := Float.ofInt i
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  div := (· / ·)
  neg x := -x
  abs := Float.abs
  lt a b := decide (a < b)
  le a b := decide (a ≤ b)
  eq a b := a == b
  intDiv a b := fs.find ("intDiv" ++ ser a ++ ser b)
  fn n xs := fs.find (n ++ ser xs)
  fnR n xs := fr.find (n ++ ser xs)
  toInt n xs := is.find (n ++ ser xs)
  round x d := fs.find ("round" ++ ser x ++ ser d)
  fmt n x := ss.find (n ++ ser x)
  sum xs := fs.find ("sum" ++ ser xs)
  sorted xs := ls.find ("sorted" ++ ser xs)

private def isNegZero (x : Float) : Bool := x == 0 && x.toBits != 0

instance : JsNum Float where
  min2 a b := if a.isNaN || b.isNaN then 0.0 / 0.0 else if a < b then a else if b < a then b else if isNegZero a then a else b
  max2 a b := if a.isNaN || b.isNaN then 0.0 / 0.0 else if a > b then a else if b > a then b else if isNegZero a then b else a

end NL
