import MapFolding.FastCorrectness
import MapFolding.Exact

/-! Compare both polynomial solvers with the separate SAT encoding of
the static stack problem. Each proof goes through `FlatFoldable`. -/

namespace MapFolding.GluingCandidate

variable {n : Nat}

/-- The gluing solver and the separate SAT reference agree on every
fully labelled nonempty map. -/
theorem solveAssignment_eq_exact (mv : Assignment (n + 1)) :
    solveAssignment mv = Exact.solve mv := by
  have h := (solveAssignment_correct mv).trans (Exact.solve_iff mv).symm
  cases a : solveAssignment mv <;> cases b : Exact.solve mv <;> simp_all

/-- The linear preprocessing steps preserve agreement with the SAT reference. -/
theorem solveAssignmentFast_eq_exact (mv : Assignment (n + 1)) :
    solveAssignmentFast mv = Exact.solve mv :=
  (solveAssignmentFast_eq mv).trans (solveAssignment_eq_exact mv)

end MapFolding.GluingCandidate
