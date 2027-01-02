import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Set.Defs
import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Policy.Structural
import MapFolding.AbstractBridge

/-!
# The complexity of map folding

Can a rectangular map fold into a single square with a prescribed mountain
or valley fold at each unit crease? Jack Edmonds posed this problem in
August 1997. (Here we ask for an instantaneous folding, meaning a layer
order that respects the crease labels and avoids crossings on each side
of the square, not a continuous folding motion.)

This file defines instantaneous folding and proves the complexity classification
for fixed and variable numbers of rows. To check that the formalization
answers the intended question, it suffices to read the definitions and
theorem statement here. Lean checks the proof through `AbstractBridge.lean`
and the rest of the development.
-/

namespace MapFolding.Abstract

/-- In a map with `m` rows and `n` columns, cell `(i, j)` lies in row `i`
and column `j`. We number both from zero, starting at the top left.
Thus `Fin m` gives the row indices `0, …, m − 1`. -/
abbrev Cell (m n : ℕ) := Fin m × Fin n

/-- A unit crease separates adjacent cells. The crease `horizontal i j`
lies just below cell `(i, j)`, and `vertical i j` lies just to its right.
There are `m − 1` gaps between rows and `n − 1` gaps between columns. -/
inductive Crease (m n : ℕ) where
  | horizontal (i : Fin (m - 1)) (j : Fin n)
  | vertical (i : Fin m) (j : Fin (n - 1))

/- In the following definitions, `m` and `n` are the dimensions of the map.
The braces let Lean infer them from a crease. -/
variable {m n : ℕ}

/-- Each crease lands on one of the four sides of the folded unit square. -/
inductive Side where
  | top | bottom | left | right

/-- Successive parallel creases alternate between opposite sides of the
folded square. We keep the top left cell in its original orientation. -/
def side : Crease m n → Side
  | .horizontal i _ => if Even (i : ℕ) then .bottom else .top
  | .vertical _ j => if Even (j : ℕ) then .right else .left

/-- The row or column indices `(i, i + 1)` on either side of a crease
with index `i`. Here, `i.castSucc` and `i.succ` turn a gap index in
`Fin (k - 1)` into an index in `Fin k`. The first keeps the value `i`
and the second adds 1. Because no gap exists when `k = 0`, Lean only
needs the `_ + 1` case. -/
def adjacentIndices : {k : ℕ} → Fin (k - 1) → Fin k × Fin k
  | _ + 1, i => (i.castSucc, i.succ)

/-- The cells on either side of a crease, in reading order. -/
def adjacentCells : Crease m n → Cell m n × Cell m n
  | .horizontal i j => let (a, b) := adjacentIndices i; ((a, j), (b, j))
  | .vertical i j => let (a, b) := adjacentIndices j; ((i, a), (i, b))

/-- A mountain (`true`) puts the cell with even `row + column` below its
odd neighbor; a valley (`false`) reverses that order. This checkerboard
rule accounts for the flip in orientation across each crease. The pair
lists the lower cell first. -/
def lowerUpper (isMountain : Crease m n → Bool) (s : Crease m n) : Cell m n × Cell m n :=
  let (a, b) := adjacentCells s
  if isMountain s == decide (Even (a.1 + a.2 : ℕ)) then (a, b) else (b, a)

/-- A map folds flat if its cells can be stacked in distinct layers,
numbered from bottom to top, respecting every crease label and avoiding
crossings. Two creases on the same side cross if their layers alternate.
Forbidding `a < c < b < d` for every ordered pair also rules out
`c < a < d < b`. We reject zero dimensions. -/
def Folds (m n : ℕ) (isMountain : Crease m n → Bool) : Prop :=
  0 < m ∧ 0 < n ∧
  ∃ r : Cell m n → Fin (m * n), Function.Injective r ∧
    (∀ s : Crease m n,
      let (a, b) := lowerUpper isMountain s
      r a < r b) ∧
    ∀ s t : Crease m n, side s = side t →
      let (a, b) := lowerUpper isMountain s
      let (c, d) := lowerUpper isMountain t
      ¬ (r a < r c ∧ r c < r b ∧ r b < r d)

/-- For a fixed height `m`, an input specifies the width `n` and whether
each crease is a mountain (`true`) or a valley (`false`). When both
dimensions vary, a rectangular input also specifies the height `m`. -/
structure Map (m : ℕ) where
  n : ℕ
  isMountain : Crease m n → Bool

structure Rectangle where
  m : ℕ
  n : ℕ
  isMountain : Crease m n → Bool

def fixedHeight (m : ℕ) : Set (Map m) := {x | Folds m x.n x.isMountain}

def rectangles : Set Rectangle := {x | Folds x.m x.n x.isMountain}

/-!
We encode each input dimension in unary and each crease assignment as a
table of Booleans (horizontal creases then vertical creases, in row-major
order) using cslib-frontier's derived structural encodings. Inside this
section, `open scoped` activates those two encoding policies for the
`derive_*` commands below without bringing unqualified names into scope.
-/
section
open scoped Turing.MultiTapeTM.EncodingPolicy.Structural
  Turing.MultiTapeTM.EncodingPolicy.UnaryNat

derive_table_encoding encLabels (m : ℕ) (n : ℕ) : Crease m n → Bool
derive_encoding encMap (m : ℕ) : Map m
derive_encoding encRectangle : Rectangle
end

/-!
We use cslib-frontier's multitape Turing machines and measure input size
in bits. A problem is in **P** if a machine halts on every encoded instance
in polynomial time and answers correctly. In **NP**, the yes instances
are exactly those with a certificate of polynomial length accepted by a
polynomial-time verifier. An **NP-complete** problem is in NP and every
problem in NP reduces to it by a total polynomial-time function preserving
both yes and no answers.
-/

/-- **Map folding theorem.** Every one-row assignment folds. For one or two
rows, foldability is in P. It is NP-complete for every fixed height of at
least three and when both dimensions are part of the input. -/
theorem mapFolding :
    (∀ n, 0 < n → ∀ isMountain : Crease 1 n → Bool, Folds 1 n isMountain) ∧
    (∀ m, 1 ≤ m → m ≤ 2 → fixedHeight m ∈ Cslib.Complexity.P (encMap m)) ∧
    (∀ m, 3 ≤ m → Cslib.Complexity.NPComplete (encMap m) (fixedHeight m)) ∧
    Cslib.Complexity.NPComplete encRectangle rectangles :=
  AbstractBridge.mapFolding

end MapFolding.Abstract
