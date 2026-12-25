import MapFolding.PackedClear
import MapFolding.PackedBalance
import MapFolding.NorthForkReduction

/-! Completeness of the gluing algorithm for fully labelled two-row
maps. Start from any static folding, minimize splits and containments,
and read a checked drawing from the resulting stack. -/

namespace MapFolding.GluingCandidate

open RayDiagram.Sweep.Packed

/-- Each static flat folding gives acceptance by the cached gluing algorithm. -/
theorem solveAssignment_complete {n : Nat} (mv : Assignment (n + 1))
    (folded : FlatFoldable mv) : solveAssignment mv = true := by
  refine solveAssignment_complete_of_no_forks ?_ mv folded
  intro w head tail _ old
  obtain ⟨s, minim, small⟩ := minimum_exists old
  exact ⟨s, forkFree_of_minimum (by rw [head]; rfl) tail minim small⟩

/-- The corresponding statement for words, with either initial seam. -/
theorem solveWordCached_complete (first : Bool) (w : List Junction)
    (folded : FlatFoldable (Assignment.fromJunctions first w.get)) :
    solveWordCached w = true := by
  simpa [solveAssignment, List.map_get_finRange] using
    solveAssignment_complete (Assignment.fromJunctions first w.get) folded

/-- A geometrically valid stack always admits a checked ray diagram. -/
theorem diagram_of_flatFoldable (first : Bool) (w : List Junction)
    (folded : FlatFoldable (Assignment.fromJunctions first w.get)) :
    ∃ runs, RayDiagram.word runs = w ∧ RayDiagram.check runs = true :=
  (AcceptedGap.solveWordCached_iff_diagram w).mp (solveWordCached_complete first w folded)

theorem remainingNorthAfterForks : RemainingNorthAfterForks :=
  solveAssignment_complete_iff_remaining_north_after_forks.mp solveAssignment_complete

end MapFolding.GluingCandidate
