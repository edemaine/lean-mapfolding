import Std

/-! Static flat folding for a rectangular grid, with zero-based coordinates.
We use the strict-order formulation of Nazeeh Abdul-Hadi's three-row
development (open-mathematics, problems/09-map-folding/lean/MapFolding.lean).
A true label is a mountain. On an even square a mountain puts the
first endpoint below the second, as in MapFolding.Stack. -/

namespace MapFolding.Common

abbrev Cell (m n : Nat) := Fin m × Fin n
abbrev Ranking (m n : Nat) := Cell m n → Fin (m * n)

inductive Segment (m n : Nat) where
  | horizontal (row : Fin (m - 1)) (col : Fin n)
  | vertical (row : Fin m) (col : Fin (n - 1))
  deriving DecidableEq

inductive Side where
  | top | bottom | left | right
  deriving DecidableEq

abbrev Assignment (m n : Nat) := Segment m n → Bool

variable {m n : Nat}

def Segment.first : Segment m n → Cell m n
  | .horizontal i j => (⟨i.val, by omega⟩, j)
  | .vertical i j => (i, ⟨j.val, by omega⟩)

def Segment.second : Segment m n → Cell m n
  | .horizontal i j => (⟨i.val + 1, by omega⟩, j)
  | .vertical i j => (i, ⟨j.val + 1, by omega⟩)

theorem Segment.distinct (s : Segment m n) : s.first ≠ s.second := by
  cases s <;> simp [first, second, Fin.ext_iff]

def Segment.side : Segment m n → Side
  | .horizontal i _ => if i.val % 2 = 0 then .bottom else .top
  | .vertical _ j => if j.val % 2 = 0 then .right else .left

def firstBelow (a : Assignment m n) (s : Segment m n) : Bool :=
  a s == decide ((s.first.1.val + s.first.2.val) % 2 = 0)

def lower (a : Assignment m n) (s : Segment m n) : Cell m n :=
  if firstBelow a s then s.first else s.second

def upper (a : Assignment m n) (s : Segment m n) : Cell m n :=
  if firstBelow a s then s.second else s.first

def Alternates {α : Type} (lt : α → α → Prop) (a b c d : α) : Prop :=
  (lt a c ∧ lt c b ∧ lt b d) ∨ (lt c a ∧ lt a d ∧ lt d b)

instance {α : Type} (lt : α → α → Prop) [DecidableRel lt] (a b c d : α) :
    Decidable (Alternates lt a b c d) := by unfold Alternates; infer_instance

def ValidStack (a : Assignment m n) (lt : Cell m n → Cell m n → Prop) : Prop :=
  (∀ x, ¬ lt x x) ∧
  (∀ ⦃x y z⦄, lt x y → lt y z → lt x z) ∧
  (∀ x y, x ≠ y → lt x y ∨ lt y x) ∧
  (∀ s, lt (lower a s) (upper a s)) ∧
  (∀ s t : Segment m n, s.side = t.side →
    ¬ Alternates lt (lower a s) (upper a s) (lower a t) (upper a t))

def FlatFoldable (a : Assignment m n) : Prop := ∃ lt, ValidStack a lt

def ValidRanking (a : Assignment m n) (r : Ranking m n) : Prop :=
  ValidStack a fun x y => r x < r y

def cells (m n : Nat) : List (Cell m n) :=
  (List.finRange m).flatMap fun i => (List.finRange n).map (i, ·)

def segments (m n : Nat) : List (Segment m n) :=
  ((cells (m - 1) n).map fun e => .horizontal e.1 e.2) ++
  ((cells m (n - 1)).map fun e => .vertical e.1 e.2)

@[simp] theorem mem_cells (x : Cell m n) : x ∈ cells m n := by
  cases x; simp [cells]

@[simp] theorem mem_segments (s : Segment m n) : s ∈ segments m n := by
  cases s <;> simp [segments]

@[simp] theorem length_cells (m n : Nat) : (cells m n).length = m * n := by
  simp [cells, List.length_flatMap, List.map_const']

@[simp] theorem length_segments (m n : Nat) :
    (segments m n).length = (m - 1) * n + m * (n - 1) := by
  simp [segments]

end MapFolding.Common
