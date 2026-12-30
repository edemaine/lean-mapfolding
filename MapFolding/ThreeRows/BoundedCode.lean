-- Adapted from Nazeeh Abdul-Hadi’s three-row proof. See README.md for provenance.
import MapFolding.ThreeRows.ColumnLengths

set_option autoImplicit true

/-! Expressions for the width and crease labels of a three-row map.
The read-only tape exposes the clause count, literal signs and equality
of variable names. MapFolding.Complexity.BoundedTime proves polynomial
time directly for the evaluation function below. -/
namespace ThreeRows.Bounded
open Columns

abbrev Tape := Nat → Nat → Nat → Nat → Nat

structure State where
  tape : Tape
  reg : Nat → Nat

def State.push (s : State) (k : Nat) : State :=
  ⟨s.tape,fun i => match i with | 0 => k | j+1 => s.reg j⟩

inductive Op
  | add | sub | mul | div | mod | eq | lt

def Op.act : Op → Nat → Nat → Nat
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .eq, a, b => if a = b then 1 else 0
  | .lt, a, b => if a < b then 1 else 0

/-- The body of a sum receives its index in register zero.
Previous register values are shifted up by one. -/
inductive Code
  | lit (n : Nat)
  | reg (i : Nat)
  | read (field : Nat) (x y z : Code)
  | op (f : Op) (x y : Code)
  | branch (test yes no : Code)
  | sum (limit body : Code)

def Code.val : Code → State → Nat
  | .lit n, _ => n
  | .reg i, s => s.reg i
  | .read f x y z, s => s.tape f (x.val s) (y.val s) (z.val s)
  | .op f x y, s => f.act (x.val s) (y.val s)
  | .branch t x y, s => if t.val s = 0 then y.val s else x.val s
  | .sum n f, s => sums (fun i => f.val (s.push i)) (n.val s)

end ThreeRows.Bounded
