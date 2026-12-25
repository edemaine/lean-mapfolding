import MapFolding.Correctness
import MapFolding.CeilingCapOrders
import MapFolding.Exact
import MapFolding.NorthForkReduction

/-! Consequences that connect the decision theorem and the sweep
to the other characterizations of foldability in this project. -/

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

theorem remainingNorthAfterForks : RemainingNorthAfterForks :=
  solveAssignment_complete_iff_remaining_north_after_forks.mp solveAssignment_complete

variable {n : Nat}

/-- The gluing solver and the separate SAT reference agree on every
fully labelled nonempty map. -/
theorem solveAssignment_eq_exact (mv : Assignment (n + 1)) :
    solveAssignment mv = Exact.solve mv := by
  have h := (solveAssignment_correct mv).trans (Exact.solve_iff mv).symm
  cases a : solveAssignment mv <;> cases b : Exact.solve mv <;> simp_all

end GluingCandidate

end MapFolding
