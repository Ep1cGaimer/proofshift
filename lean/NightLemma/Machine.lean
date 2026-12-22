import NightLemma.Core
/-!
# Fixed-size integers, for C++ and Java

A Java `int` is an `Int32` and a `long` is an `Int64`: `+`, `-` and `*` wrap around, as in Java.
C++ `unsigned` and `size_t` wrap too. Signed C++ arithmetic uses `cAdd`, `cSub` and the others
below: they give the exact result, or `.error .ub` when it doesn't fit, because the C++ standard
leaves signed overflow undefined.
-/
namespace NL

/-- An integer type of fixed size, with the facts that tie it to the whole numbers. -/
class Machine (α : Type) where
  toInt : α → Int
  /-- Wraps around when the number doesn't fit. -/
  ofInt : Int → α
  lo : Int
  hi : Int
  toInt_ofInt : ∀ z, lo ≤ z → z ≤ hi → toInt (ofInt z) = z
  ofInt_toInt : ∀ a, ofInt (toInt a) = a
  lo_le : ∀ a, lo ≤ toInt a
  le_hi : ∀ a, toInt a ≤ hi

instance : Machine Int32 where
  toInt := Int32.toInt
  ofInt := Int32.ofInt
  lo := -2147483648
  hi := 2147483647
  toInt_ofInt z h1 h2 := Int32.toInt_ofInt_of_le (by omega) (by omega)
  ofInt_toInt := Int32.ofInt_toInt
  lo_le a := by have := Int32.le_toInt a; omega
  le_hi a := by have := Int32.toInt_lt a; omega

instance : Machine Int64 where
  toInt := Int64.toInt
  ofInt := Int64.ofInt
  lo := -9223372036854775808
  hi := 9223372036854775807
  toInt_ofInt z h1 h2 := Int64.toInt_ofInt_of_le (by omega) (by omega)
  ofInt_toInt := Int64.ofInt_toInt
  lo_le a := by have := Int64.le_toInt a; omega
  le_hi a := by have := Int64.toInt_lt a; omega

instance : Machine UInt32 where
  toInt a := (a.toNat : Int)
  ofInt z := UInt32.ofNat (z % 4294967296).toNat
  lo := 0
  hi := 4294967295
  toInt_ofInt z h1 h2 := by
    have : (z % 4294967296).toNat = z.toNat := by omega
    rw [this, UInt32.toNat_ofNat']
    omega
  ofInt_toInt a := by
    have := a.toNat_lt
    have h : ((a.toNat : Int) % 4294967296).toNat = a.toNat := by omega
    rw [h]; simp
  lo_le a := by omega
  le_hi a := by have := a.toNat_lt; omega

instance : Machine UInt64 where
  toInt a := (a.toNat : Int)
  ofInt z := UInt64.ofNat (z % 18446744073709551616).toNat
  lo := 0
  hi := 18446744073709551615
  toInt_ofInt z h1 h2 := by
    have : (z % 18446744073709551616).toNat = z.toNat := by omega
    rw [this, UInt64.toNat_ofNat']
    omega
  ofInt_toInt a := by
    have := a.toNat_lt
    have h : ((a.toNat : Int) % 18446744073709551616).toNat = a.toNat := by omega
    rw [h]; simp
  lo_le a := by omega
  le_hi a := by have := a.toNat_lt; omega

variable {α β : Type} [Machine α] [Machine β]

/-- A cast between integer types. A number that doesn't fit wraps around, in Java and since C++20 in C++. -/
def conv (a : α) : β := Machine.ofInt (Machine.toInt a)

/-- The exact result, or undefined behaviour when it doesn't fit. -/
def checked (z : Int) : Res α :=
  if Machine.lo α ≤ z ∧ z ≤ Machine.hi α then .ok (Machine.ofInt z) else .error .ub

def cAdd (a b : α) : Res α := checked (Machine.toInt a + Machine.toInt b)
def cSub (a b : α) : Res α := checked (Machine.toInt a - Machine.toInt b)
def cMul (a b : α) : Res α := checked (Machine.toInt a * Machine.toInt b)
def cNeg (a : α) : Res α := checked (-Machine.toInt a)

/-- C++ `a / b`: rounds toward zero. By zero, or when the result doesn't fit, it is undefined. -/
def cDiv (a b : α) : Res α :=
  if Machine.toInt b = 0 then .error .ub else checked (Int.tdiv (Machine.toInt a) (Machine.toInt b))

/-- C++ `a % b`: undefined where `a / b` is. -/
def cRem (a b : α) : Res α := do
  let _ ← cDiv a b
  checked (Int.tmod (Machine.toInt a) (Machine.toInt b))

/-- C++ `a << n` and `a >> n`: undefined unless `n` is at least 0 and smaller than the type's width. -/
def cShl (width : Int) (a : α) (n : Int) : Res α :=
  if 0 ≤ n ∧ n < width then .ok (Machine.ofInt (Machine.toInt a * 2 ^ n.toNat)) else .error .ub
def cShr (width : Int) (a : α) (n : Int) : Res α :=
  if 0 ≤ n ∧ n < width then .ok (Machine.ofInt (Machine.toInt a / 2 ^ n.toNat)) else .error .ub

/-- Java `a / b` and `a % b`: `ArithmeticException` when `b` is 0, and `MIN_VALUE / -1` wraps around. -/
def jDiv [DecidableEq α] [Div α] (a b : α) : Res α :=
  if b = Machine.ofInt 0 then .error .zeroDiv else .ok (a / b)
def jRem [DecidableEq α] [Mod α] (a b : α) : Res α :=
  if b = Machine.ofInt 0 then .error .zeroDiv else .ok (a % b)

/-- Java `a >>> n`: shifts in zeros. The width is 32 or 64, and only the low bits of `n` count. -/
def jUShr (width : Int) (a : α) (n : α) : α :=
  Machine.ofInt ((Machine.toInt a % 2 ^ width.toNat) / 2 ^ (Machine.toInt n % width).toNat)

/-- The values of `i` in `for (i = a; i < b; i++)`. -/
def mRange (a b : α) : List α :=
  (List.range (Machine.toInt b - Machine.toInt a).toNat).map fun k : Nat => Machine.ofInt (Machine.toInt a + k)

/-- The values of `i` in `for (i = a; i > b; i--)`. -/
def mRangeDown (a b : α) : List α :=
  (List.range (Machine.toInt a - Machine.toInt b).toNat).map fun k : Nat => Machine.ofInt (Machine.toInt a - k)

section Lists
variable {γ : Type}

/-- The value inside an optional, or an error when there is none. -/
def need (e : Err) : Option γ → Res γ
  | some x => .ok x
  | none => .error e

/-- `xs[i]`, with the error the language gives outside the list: `.index` in Java, `.ub` in C++. -/
def idx (e : Err) (xs : List γ) (i : Int) : Res γ :=
  if 0 ≤ i then
    match xs[i.toNat]? with
    | some x => .ok x
    | none => .error e
  else .error e

/-- `xs[i] = f(xs[i])`. -/
def idxModify (e : Err) (xs : List γ) (i : Int) (f : γ → Res γ) : Res (List γ) :=
  if 0 ≤ i then
    match xs[i.toNat]? with
    | some x => do
      let y ← f x
      pure (xs.set i.toNat y)
    | none => .error e
  else .error e

/-- A new array of `n` equal items. A negative size is an error. -/
def filled (n : Int) (x : γ) : Res (List γ) :=
  if 0 ≤ n then .ok (List.replicate n.toNat x) else .error .value

/-- Sorting whole numbers. -/
def mSorted (xs : List α) : List α := xs.mergeSort fun a b => decide (Machine.toInt a ≤ Machine.toInt b)

/-- C++ `std::sort` on doubles: undefined when one of them is NaN. -/
def cSortF {F : Type} [Flt F] (xs : List F) : Res (List F) :=
  if xs.all (fun x => Flt.eq x x) = true then .ok (Flt.sorted xs) else .error .ub

end Lists

end NL
