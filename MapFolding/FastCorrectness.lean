import MapFolding.FastCancel
import MapFolding.FastCost
import MapFolding.FastScan
import MapFolding.FastTrim

/-! Linear preprocessing preserves the result of the gluing algorithm.
On a normalized word an adjacent EW is an obstruction. If there
is no E before W at all, the peak construction supplies a diagram. -/

namespace MapFolding.GluingCandidate

namespace Preprocess

theorem core_eq (w : List Junction) : solveWordCached (core w) = solveWordCached w := by
  rw [core, trim_eq, cancel_eq]

open List in
private theorem no_adjacent (w : List Junction) (ok : solveWordCached (core w) = true) :
    ¬ [.east, .west] <:+: core w := by
  obtain empty | ⟨first, last⟩ := trim_rays (cancel w)
  · simp [core, empty]
  have flat := solveWordCached_sound false (core w) ok
  exact RayBoundedAlternatingValleys.not_infix_east_west
    (fun bad => bad.not_flatFoldable false flat)
    (trim_reduced (cancel_reduced w)) (List.infix_refl _) first last

theorem search_core_eq (w : List Junction) : search (core w) = solveWordCached (core w) := by
  simp only [search]
  by_cases a : (scan (core w)).adjacent = true
  · rw [ite_eq_left a]
    symm
    rw [← Bool.not_eq_true]
    exact fun ok => no_adjacent w ok ((scan_adjacent _).mp a)
  rw [ite_eq_right a]
  by_cases v : (scan (core w)).valley = true
  · rw [ite_eq_left v]
  rw [ite_eq_right v]
  exact (solveWordCached_of_no_east_before_west (mt (scan_valley _).mpr v)).symm

end Preprocess

theorem solveWordFast_eq (w : List Junction) : solveWordFast w = solveWordCached w :=
  (Preprocess.search_core_eq w).trans (Preprocess.core_eq w)

theorem solveWordFast_iff_flatFoldable (first : Bool) (w : List Junction) :
    solveWordFast w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  rw [solveWordFast_eq, solveWordCached_iff_flatFoldable first]

variable {n : Nat}

/-- After a successful decode, a drawing for the reduced word suffices
and exists precisely when the original assignment has a valid stack. -/
theorem flatFoldable_iff_core_diagram {mv : Assignment (n + 1)} {w : List Junction}
    (decoded : mv.junctions = some w) :
    FlatFoldable mv ↔ ∃ runs, RayDiagram.word runs = Preprocess.core w ∧
      RayDiagram.check runs = true := by
  rw [← solveAssignment_correct, solveAssignment, decoded,
    ← AcceptedGap.solveWordCached_iff_diagram, Preprocess.core_eq]
  rfl

theorem solveAssignmentFast_eq (mv : Assignment (n+1)) :
    solveAssignmentFast mv = solveAssignment mv := by
  rw [solveAssignmentFast, funext solveWordFast_eq, solveAssignment]

theorem solveAssignmentFast_correct (mv : Assignment (n+1)) :
    solveAssignmentFast mv = true ↔ FlatFoldable mv := by
  rw [solveAssignmentFast_eq, solveAssignment_correct]

/-- No gluing table is needed when at most four letters remain after
cancelling equal turns and trimming the two ends. -/
theorem solveAssignmentFastWork_short_core (mv : Assignment (n+1))
    (short : ∀ w, mv.junctions = some w → (Preprocess.core w).length ≤ 4) :
    (solveAssignmentFastWork mv).time ≤ 65 * n + 12 := by
  apply solveAssignmentFastWork_linear
  intro w h
  exact Preprocess.scan_short _ (Preprocess.trim_rays (Preprocess.cancel w)) (short w h)

theorem solveAssignmentFastWork_five_columns (mv : Assignment (n+1)) (small : n ≤ 4) :
    (solveAssignmentFastWork mv).time ≤ 65 * n + 12 := by
  apply solveAssignmentFastWork_short_core
  intro w h
  have len := decodeJunctionsWork_length mv ((decodeJunctionsWork_ret mv).trans h)
  exact (Preprocess.core_length w).trans (len.le.trans small)

/-- Decoding and preprocessing together add at most 65n + 12 units
to the worst-case search budget for an input with n interior vertices. -/
theorem solveAssignmentFastWork_correct (mv : Assignment (n+1)) :
    ((solveAssignmentFastWork mv).ret = true ↔ FlatFoldable mv) ∧
    (solveAssignmentFastWork mv).time ≤ 4000000065 * (n+1)^9 := by
  obtain ⟨same, bound⟩ := solveAssignmentFastWork_spec mv
  have power : n + 1 ≤ (n+1)^9 := Nat.le_self_pow (by decide : 9 ≠ 0) _
  exact ⟨by rw [same, solveAssignmentFast_correct], by omega⟩

end MapFolding.GluingCandidate
