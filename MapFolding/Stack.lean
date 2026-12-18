import Init.Data.List.FinRange
import Init.Omega

/-! Static flat foldability of a fully creased two-row grid, in the layer-order
model of Morgan §1.1.1. Ranks increase from the bottom of the stack. -/

namespace MapFolding

/-- A square is identified by its row and column. -/
abbrev Cell (n : Nat) := Fin 2 × Fin n

/-- The labels of the horizontal seam and of the vertical crease segments.
`true` is mountain and `false` is valley. -/
structure Assignment (n : Nat) where
  seam : Fin n → Bool
  vertical : Fin 2 → Fin (n - 1) → Bool

/-- Each crease joins two neighbouring squares. -/
inductive Crease (n : Nat) where
  | seam (col : Fin n)
  | vertical (row : Fin 2) (col : Fin (n - 1))

inductive Side where
  | bottom | left | right
  deriving DecidableEq

variable {n : Nat}

def Crease.first : Crease n → Cell n
  | .seam j => (0, j)
  | .vertical i j => (i, ⟨j, by have := j.isLt; omega⟩)

def Crease.second : Crease n → Cell n
  | .seam j => (1, j)
  | .vertical i j => (i, ⟨j.val + 1, by have := j.isLt; omega⟩)

/-- A 180-degree fold reverses alternate columns. The seam is on one side,
and successive vertical crease lines alternate between the two other sides. -/
def Crease.side : Crease n → Side
  | .seam _ => .bottom
  | .vertical _ j => if j.val % 2 = 0 then .right else .left

def Assignment.mountain (a : Assignment n) : Crease n → Bool
  | .seam j => a.seam j
  | .vertical i j => a.vertical i j

/-- A mountain from an even square places that square below its neighbour.
The orientation reverses at the next square in either grid direction. -/
def Assignment.firstBelow (a : Assignment n) (e : Crease n) : Bool :=
  a.mountain e == decide ((e.first.1.val + e.first.2.val) % 2 = 0)

abbrev Ranking (n : Nat) := Cell n → Fin (2 * n)

/-- Two creases on the same side cross exactly when their endpoints strictly alternate. -/
def Alternates (a b c d : Nat) : Prop :=
  let x := min a b
  let y := max a b
  let u := min c d
  let v := max c d
  (x < u ∧ u < y ∧ y < v) ∨ (u < x ∧ x < v ∧ v < y)

instance (a b c d : Nat) : Decidable (Alternates a b c d) := by
  unfold Alternates
  infer_instance

def Crosses (rank : Ranking n) (e f : Crease n) : Prop :=
  Alternates (rank e.first).val (rank e.second).val (rank f.first).val (rank f.second).val

instance (rank : Ranking n) (e f : Crease n) : Decidable (Crosses rank e f) := by
  unfold Crosses
  infer_instance

/-- A valid stack assigns distinct ranks, respects the prescribed mountain
and valley labels, and has no crossing between creases on the same side. -/
def ValidStack (a : Assignment n) (rank : Ranking n) : Prop :=
  (∀ x y, rank x = rank y → x = y) ∧
  (∀ e, (rank e.first < rank e.second ↔ a.firstBelow e = true)) ∧
  (∀ e f, e.side = f.side → ¬ Crosses rank e f)

def FlatFoldable (a : Assignment n) : Prop :=
  ∃ rank, ValidStack a rank

def cells (n : Nat) : List (Cell n) :=
  (List.finRange 2).flatMap fun i => (List.finRange n).map fun j => (i, j)

@[simp] theorem mem_cells (c : Cell n) : c ∈ cells n := by
  rcases c with ⟨i, j⟩
  simp [cells]

def creases (n : Nat) : List (Crease n) :=
  (List.finRange n).map Crease.seam ++
    (List.finRange 2).flatMap fun i => (List.finRange (n - 1)).map (Crease.vertical i)

@[simp] theorem mem_creases (e : Crease n) : e ∈ creases n := by
  cases e <;> simp [creases]

/-- Verify a proposed layer order by scanning pairs of cells and creases. -/
def checkStack (a : Assignment n) (rank : Ranking n) : Bool :=
  (cells n).all (fun x => (cells n).all fun y => decide (rank x = rank y → x = y)) &&
  (creases n).all (fun e => decide (rank e.first < rank e.second ↔ a.firstBelow e = true)) &&
  (creases n).all (fun e => (creases n).all fun f => decide (e.side = f.side → ¬ Crosses rank e f))

theorem checkStack_iff (a : Assignment n) (rank : Ranking n) :
    checkStack a rank = true ↔ ValidStack a rank := by
  simp only [checkStack, ValidStack, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    mem_cells, mem_creases, true_implies]
  exact and_assoc


/-- Turning the map over swaps mountains with valleys. -/
def Assignment.flip (a : Assignment n) : Assignment n :=
  ⟨fun j => !a.seam j, fun i j => !a.vertical i j⟩

@[simp] theorem Assignment.flip_flip (a : Assignment n) : a.flip.flip = a := by
  cases a
  simp [Assignment.flip]

private theorem flip_firstBelow (a : Assignment n) (e : Crease n) :
    a.flip.firstBelow e = !a.firstBelow e := by
  have hm : a.flip.mountain e = !a.mountain e := by cases e <;> rfl
  unfold Assignment.firstBelow
  rw [hm]
  cases a.mountain e <;> cases decide ((e.first.1.val + e.first.2.val) % 2 = 0) <;> rfl

theorem Crease.first_ne_second (e : Crease n) : e.first ≠ e.second := by
  cases e with
  | seam => simp [Crease.first, Crease.second]
  | vertical =>
    intro eq
    have h := congrArg (fun (x : Cell n) => x.2.val) eq
    simp [Crease.first, Crease.second] at h

private theorem alternates_of_reverse {m : Nat} {a b c d : Fin m}
    (h : Alternates a.val b.val c.val d.val) :
    Alternates a.rev.val b.rev.val c.rev.val d.rev.val := by
  simp only [Alternates, Fin.val_rev] at *
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  omega

/-- Turning a valid stack over reverses its rank order. -/
theorem ValidStack.flip {a : Assignment n} {rank : Ranking n} (h : ValidStack a rank) :
    ValidStack a.flip (fun c => (rank c).rev) := by
  refine ⟨fun x y eq => h.1 x y (Fin.rev_inj.mp eq), ?_, ?_⟩
  · intro e
    simp only [Fin.rev_lt_rev, flip_firstBelow]
    have original := h.2.1 e
    have distinct : rank e.first ≠ rank e.second :=
      fun eq => e.first_ne_second (h.1 _ _ eq)
    have reverse : rank e.second < rank e.first ↔ ¬ rank e.first < rank e.second := by
      have ne : (rank e.first).val ≠ (rank e.second).val := fun eq => distinct (Fin.ext eq)
      simp only [Fin.lt_def]
      omega
    rw [reverse, original]
    cases a.firstBelow e <;> decide
  · intro e f same crosses
    apply h.2.2 e f same
    have rev := alternates_of_reverse
      (a := (rank e.first).rev) (b := (rank e.second).rev)
      (c := (rank f.first).rev) (d := (rank f.second).rev) crosses
    simpa only [Crosses, Fin.rev_rev] using rev

theorem flatFoldable_flip (a : Assignment n) : FlatFoldable a.flip ↔ FlatFoldable a := by
  constructor
  · rintro ⟨rank, h⟩
    exact ⟨_, by simpa using h.flip⟩
  · rintro ⟨rank, h⟩
    exact ⟨_, h.flip⟩

end MapFolding
