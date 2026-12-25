import MapFolding.AssignmentCost
import MapFolding.CeilingCapOrders
import MapFolding.Exact
import MapFolding.PackedCompleteness
import MapFolding.SweepExecution

/-! Correctness of the polynomial-time gluing solver for static
flat foldability of fully labelled two-row maps. The number of columns
is `n + 1`, so the input has `n` interior junctions. -/

namespace MapFolding

open RayDiagram.Sweep

/-- Every checked indexed drawing has a stack respecting the heights
of its overlapping segments, for either choice of first seam. -/
theorem ComponentAssembly.compatibleDrawingOrders (w : List Junction) :
    ComponentAssembly.CompatibleDrawingOrders w := by
  intro x h order inj stations checked first
  obtain ⟨geo, balance⟩ := (RayFaceAccounting.check_iff_indexed_balance order inj).mp checked
  have scene : Scene x h := ⟨order, inj, stations, geo, balance⟩
  exact scene.compatible first

namespace GluingCandidate

/-- Sweep the checked indexed drawing supplied by a successful gluing.
The sign of the initial seam may be chosen freely. -/
theorem solveWordCached_sound (first : Bool) (w : List Junction)
    (yes : solveWordCached w = true) :
    FlatFoldable (Assignment.fromJunctions first w.get) := by
  obtain ⟨x, h, order, inj, stations, geo, balance⟩ :=
    (solveWordCached_iff_indexed_balance w).mp yes
  have scene : Scene x h := ⟨order, inj, stations, geo, balance⟩
  exact (flatFoldable_iff_word _ w.get (Assignment.fromJunctions_decode first w.get)).mpr
    scene.folded

theorem solveWordCached_iff_flatFoldable (first : Bool) (w : List Junction) :
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) :=
  ⟨solveWordCached_sound first w, solveWordCached_complete first w⟩

theorem solveWord_iff_flatFoldable (first : Bool) (w : List Junction) :
    solveWord w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  rw [← solveWordCached_eq, solveWordCached_iff_flatFoldable first]

/-- Equivalence of static foldability and the existence of a ray diagram. -/
theorem flatFoldable_iff_diagram (first : Bool) (w : List Junction) :
    FlatFoldable (Assignment.fromJunctions first w.get) ↔
      ∃ runs, RayDiagram.word runs = w ∧ RayDiagram.check runs = true :=
  (solveWordCached_iff_flatFoldable first w).symm.trans (AcceptedGap.solveWordCached_iff_diagram w)

variable {n : Nat}

theorem solveAssignment_sound (mv : Assignment (n + 1))
    (yes : solveAssignment mv = true) : FlatFoldable mv :=
  solveAssignment_sound_iff_word.mpr (solveWordCached_sound false) mv yes

/-- The cached algorithm accepts precisely the maps with a valid
layer order, including maps with a single column. -/
theorem solveAssignment_correct (mv : Assignment (n + 1)) :
    solveAssignment mv = true ↔ FlatFoldable mv :=
  ⟨solveAssignment_sound mv, solveAssignment_complete mv⟩

theorem solveAssignment_eq_false_iff (mv : Assignment (n + 1)) :
    solveAssignment mv = false ↔ ¬ FlatFoldable mv := by
  rw [← solveAssignment_correct mv, Bool.not_eq_true]

/-- The gluing solver and the separate SAT reference agree on every
fully labelled nonempty map. -/
theorem solveAssignment_eq_exact (mv : Assignment (n + 1)) :
    solveAssignment mv = Exact.solve mv := by
  have h := (solveAssignment_correct mv).trans (Exact.solve_iff mv).symm
  cases a : solveAssignment mv <;> cases b : Exact.solve mv <;> simp_all

/-- Correctness and the degree-nine word-RAM bound for the same
CSLib computation, including decoding the crease labels. -/
theorem solveAssignmentWork_correct (mv : Assignment (n + 1)) :
    ((solveAssignmentWork mv).ret = true ↔ FlatFoldable mv) ∧
    (solveAssignmentWork mv).time ≤ 4000000020 * (n + 1) ^ 9 :=
  ⟨by rw [solveAssignmentWork_ret, solveAssignment_correct], solveAssignmentWork_polynomial mv⟩

/-- A decision procedure for use in downstream proofs. -/
def decideFlatFoldable (mv : Assignment (n + 1)) : Decidable (FlatFoldable mv) :=
  decidable_of_iff (solveAssignment mv = true) (solveAssignment_correct mv)

end GluingCandidate

end MapFolding
