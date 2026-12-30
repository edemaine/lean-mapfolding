import MapFolding.AbstractBridge

/-!
# The complexity of map folding

Can a rectangular grid fold into one square with a prescribed mountain or
valley fold at each unit crease? We ask for a static stack of cells, with
no requirement that a continuous motion reach it.

This file defines such a stack and proves the complexity classification
for fixed and variable numbers of rows. To check that the formalization
answers the intended question, it suffices to read the definitions and
theorem statement here. Lean checks the proof through `AbstractBridge.lean`
and the rest of the development.
-/

namespace MapFolding.Abstract

/-- A cell of an `m × n` map has a row and a column, both numbered from zero
starting at the top left. -/
abbrev Cell (m n : ℕ) := Fin m × Fin n

/-- A horizontal crease lies just below cell `(i, j)` and a vertical crease
just to its right. Only interior unit segments are creases. -/
inductive Crease (m n : ℕ) where
  | horizontal (i : Fin (m - 1)) (j : Fin n)
  | vertical (i : Fin m) (j : Fin (n - 1))

inductive Side where
  | top | bottom | left | right

variable {m n : ℕ}

/-- Successive parallel creases alternate between opposite sides of the
folded square. We keep the top left cell in its original orientation. -/
def side : Crease m n → Side
  | .horizontal i _ => if i.val % 2 = 0 then .bottom else .top
  | .vertical _ j => if j.val % 2 = 0 then .right else .left

/-- The two cells on either side of a crease, in reading order on the
unfolded map. -/
def cells : Crease m n → Cell m n × Cell m n
  | .horizontal i j => ((⟨i.val, by omega⟩, j), (⟨i.val + 1, by omega⟩, j))
  | .vertical i j => ((i, ⟨j.val, by omega⟩), (i, ⟨j.val + 1, by omega⟩))

/-- A mountain is `true` and a valley is `false`. List the horizontal creases
first, then the vertical creases, each in row-major order. The length
check in `Folds` ensures that the default value is never needed. -/
def mountain (labels : List Bool) : Crease m n → Bool
  | .horizontal i j => labels[i.val * n + j.val]?.getD false
  | .vertical i j => labels[(m - 1) * n + i.val * (n - 1) + j.val]?.getD false

/-- A mountain puts the cell with even `row + column` below its odd neighbor.
A valley reverses that order. This checkerboard rule accounts for the flip
in orientation across each crease. The pair lists the lower cell first. -/
def lowerUpper (labels : List Bool) (s : Crease m n) : Cell m n × Cell m n :=
  let (a, b) := cells s
  if mountain labels s == decide ((a.1.val + a.2.val) % 2 = 0) then (a, b) else (b, a)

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
problem in NP reduces to it by a total
polynomial-time function preserving both yes and no answers.
-/

/-- **Map folding theorem.** Every one-row assignment folds. For one or two
rows, foldability is in P. It is NP-complete for every fixed height of at
least three and when both dimensions are part of the input. -/
theorem mapFolding :
    (∀ n, 0 < n → ∀ labels : List Bool, labels.length = n - 1 → Folds 1 n labels) ∧
    (∀ m, 1 ≤ m → m ≤ 2 → fixedHeight m ∈ Cslib.Complexity.P encMap) ∧
    (∀ m, 3 ≤ m → Cslib.Complexity.NPComplete encMap (fixedHeight m)) ∧
    Cslib.Complexity.NPComplete encRectangle rectangles := by
  apply AbstractBridge.classification Folds
  intro m n labels
  refine AbstractBridge.folds_iff (m := m) (n := n) labels (lowerUpper labels) side
    (fun | .horizontal i j => .horizontal i j | .vertical i j => .vertical i j)
    (fun | .top => .top | .bottom => .bottom | .left => .left | .right => .right) ?_ ?_ ?_ ?_
  · rintro (⟨i, j⟩ | ⟨i, j⟩)
    · exact ⟨.horizontal i j, rfl⟩
    · exact ⟨.vertical i j, rfl⟩
  · intro a b
    cases a <;> cases b <;> simp
  · intro s
    cases s <;> simp only [side, Common.Segment.side] <;> split <;> rfl
  · intro s
    cases s <;> rfl

end MapFolding.Abstract
