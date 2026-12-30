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

/-- A unit crease separates two adjacent cells. The two cases of the
disjoint union `⊕` are horizontal (`.inl (i, j)`, just below cell `(i, j)`)
and vertical (`.inr (i, j)`, just to its right). There are `m − 1` gaps
between consecutive rows and `n − 1` gaps between consecutive columns. -/
abbrev Crease (m n : ℕ) := (Fin (m - 1) × Fin n) ⊕ (Fin m × Fin (n - 1))

/- In the following definitions, `m` and `n` are the dimensions of the map.
The braces let Lean infer them from a crease. -/
variable {m n : ℕ}

/-- Each crease lands on one of the four sides of the folded unit square. -/
abbrev Side := Fin 4
def top : Side := 0
def bottom : Side := 1
def left : Side := 2
def right : Side := 3

/-- Successive parallel creases alternate between opposite sides of the
folded square. We keep the top left cell in its original orientation. -/
def side : Crease m n → Side
  | .inl (i, _) => if (i : ℕ) % 2 = 0 then bottom else top
  | .inr (_, j) => if (j : ℕ) % 2 = 0 then right else left

/-- Gap `i` separates indices `i` and `i + 1`. Going from gaps to cells,
`castSucc` keeps the index and `succ` adds one. With zero cells there
are no gaps (`Fin.elim0`). -/
def adjacent : {k : ℕ} → Fin (k - 1) → Fin k × Fin k
  | 0, i => Fin.elim0 i
  | _ + 1, i => (i.castSucc, i.succ)

/-- The cells on either side of a crease, in reading order. -/
def cells : Crease m n → Cell m n × Cell m n
  | .inl (i, j) => let (a, b) := adjacent i; ((a, j), (b, j))
  | .inr (i, j) => let (a, b) := adjacent j; ((i, a), (i, b))

/-- A mountain is `true` and a valley is `false`. List the horizontal creases
first, then the vertical creases, each in row-major order. The length
check in `Folds` ensures that the default value is never needed. -/
def mountain (labels : List Bool) : Crease m n → Bool
  | .inl (i, j) => labels[i * n + j]?.getD false
  | .inr (i, j) => labels[(m - 1) * n + i * (n - 1) + j]?.getD false

/-- A mountain puts the cell with even `row + column` below its odd neighbor.
A valley reverses that order. This checkerboard rule accounts for the flip
in orientation across each crease. The pair lists the lower cell first. -/
def lowerUpper (labels : List Bool) (s : Crease m n) : Cell m n × Cell m n :=
  let (a, b) := cells s
  if mountain labels s == decide ((a.1 + a.2 : ℕ) % 2 = 0) then (a, b) else (b, a)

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
