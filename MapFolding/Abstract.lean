import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Set.Defs
import Mathlib.Logic.Embedding.Basic
import Cslib.Computability.Encoding.Basic
import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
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

/-- Is a crease a mountain? In `labels`, `true` means mountain and
`false` means valley. Horizontal creases come first, then
vertical creases, each in row-major order. `labels[k]?` looks up the
label at index `k`, counting from zero. `.getD false` returns that label
if present and `false` if the index is out of bounds. The length check
in `Folds` ensures that every crease has a label. -/
def isMountain (labels : List Bool) : Crease m n → Bool
  | .horizontal i j => labels[i * n + j]?.getD false
  | .vertical i j => labels[(m - 1) * n + i * (n - 1) + j]?.getD false

/-- A mountain puts the cell with even `row + column` below its odd neighbor.
A valley reverses that order. This checkerboard rule accounts for the flip
in orientation across each crease. The pair lists the lower cell first. -/
def lowerUpper (labels : List Bool) (s : Crease m n) : Cell m n × Cell m n :=
  let (a, b) := adjacentCells s
  if isMountain labels s == decide (Even (a.1 + a.2 : ℕ)) then (a, b) else (b, a)

/-- A map folds flat if its cells can be stacked in distinct layers,
numbered from bottom to top, respecting every label and avoiding crossings.
Two creases on the same side cross if their layers alternate. Forbidding
`a < c < b < d` for every ordered pair also rules out `c < a < d < b`.
We reject zero dimensions and incorrect label counts. -/
def Folds (m n : ℕ) (labels : List Bool) : Prop :=
  0 < m ∧ 0 < n ∧ labels.length = (m - 1) * n + m * (n - 1) ∧
  ∃ r : Cell m n → Fin (m * n), Function.Injective r ∧
    (∀ s : Crease m n,
      let (a, b) := lowerUpper labels s
      r a < r b) ∧
    ∀ s t : Crease m n, side s = side t →
      let (a, b) := lowerUpper labels s
      let (c, d) := lowerUpper labels t
      ¬ (r a < r c ∧ r c < r b ∧ r b < r d)

/-- For a fixed height, the input gives the width and the crease labels.
When both dimensions vary, the height comes first. Each input dimension
is unary and the list of labels uses cslib's Boolean list encoding. -/
def fixedHeight (m : ℕ) : Set (ℕ × List Bool) := {x | Folds m x.1 x.2}

def rectangles : Set (ℕ × ℕ × List Bool) := {x | Folds x.1 x.2.1 x.2.2}

def encMap : (ℕ × List Bool) ↪ List Bool :=
  Cslib.Encoding.encProd Turing.MultiTapeTM.encUnary
    (Cslib.Encoding.encList Cslib.Encoding.encBool)

def encRectangle : (ℕ × ℕ × List Bool) ↪ List Bool :=
  Cslib.Encoding.encProd Turing.MultiTapeTM.encUnary encMap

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
    (∀ n, 0 < n → ∀ labels : List Bool, labels.length = n - 1 → Folds 1 n labels) ∧
    (∀ m, 1 ≤ m → m ≤ 2 → fixedHeight m ∈ Cslib.Complexity.P encMap) ∧
    (∀ m, 3 ≤ m → Cslib.Complexity.NPComplete encMap (fixedHeight m)) ∧
    Cslib.Complexity.NPComplete encRectangle rectangles :=
  AbstractBridge.mapFolding

end MapFolding.Abstract
