import MapFolding.TerminalValleyCorrectness
import MapFolding.PeakStack

/-! Extend an anchored two-turn valley by a suffix whose west turns precede its east turns. -/

namespace MapFolding.GluingCandidate

open List RayDiagram RayMatching

/-- An anchored east-side match certifies both folding models for
every continuation whose west turns precede its east turns. -/
theorem accepted_and_folded_of_arranged_valley_continuation (first : Bool)
    {left middle : List Ray} {v : Int} (hasLeft : left ≠ [])
    (fit : Arrangable 0 v left.reverse middle) (suffix : List Junction)
    (noValley : ¬ [.east, .west] <+ suffix) :
    let w := (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west]) ++ suffix
    solveWordCached w = true ∧ FlatFoldable (Assignment.fromJunctions first w.get) := by
  let core := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west]
  let Witness (u : List Junction) :=
    (∃ (pre : List Run) (last : Run), word (pre ++ [last]) = u ∧ check (pre ++ [last]) = true ∧
      ∀ s ∈ pre, s.height < last.height) ∧
    ∀ first, ∃ layout : TunnelWallOrder first u.get,
      ([] : List Ray) = [] → ∀ i ≠ Fin.last u.length, InsideTunnel (wallInterval layout.wallRank i)
        (wallInterval layout.wallRank (Fin.last u.length))
  have both : Witness (core ++ []) := valley_arrangement_has_diagram_and_stack [] hasLeft fit
  rw [List.append_nil] at both
  change solveWordCached (core ++ suffix) = true ∧ FlatFoldable (Assignment.fromJunctions first (core ++ suffix).get)
  obtain ⟨⟨pre, last, read, checked, high⟩, stack⟩ := both
  obtain ⟨up, down, split, noEast, noWest⟩ := split_west_then_east noValley
  obtain ⟨before, final, valid, reads, highest⟩ := check_append_no_east_of_highest_finish checked high up noEast
  obtain ⟨runs, checks, finalRead⟩ := exists_check_append_no_west_of_highest_finish valid highest down noWest
  obtain ⟨layout, encloses⟩ := stack first
  have fullRead : word runs = core ++ suffix := by rw [finalRead, reads, read, split, List.append_assoc]
  exact ⟨(AcceptedGap.solveWordCached_iff_diagram _).mpr ⟨runs, fullRead, checks⟩,
    flatFoldable_append_peak_of_enclosing_terminal layout (encloses rfl) noValley⟩

/-- When the first ascending run cannot supply the anchored match,
the east-side match decides flat foldability for the whole word.
The continuation can contain any number of west turns followed by east turns. -/
theorem solveWordCached_iff_flatFoldable_of_valley_continuation (first : Bool)
    (left middle right : List Ray) (suffix : List Junction)
    (hasLeft : left ≠ []) (hasRight : right ≠ [])
    (noValley : ¬ [.east, .west] <+ suffix) (noRight : ¬ ∃ v, Arrangable 0 v right middle.reverse) :
    let w := (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels right) ++ suffix
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  let valley := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels right
  let w := valley ++ suffix
  change solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get)
  by_cases matched : ∃ v, Arrangable 0 v left.reverse middle
  · obtain ⟨v, fit⟩ := matched
    have continued (rays : List Ray) : ¬ [.east, .west] <+ valleyLabels rays ++ suffix := by
      induction rays with
      | nil => exact noValley
      | cons r rs ih =>
        intro bad
        have head : (if r = .north then Junction.north else .south) ≠ .east := by cases r <;> decide
        rcases List.sublist_cons_iff.mp bad with skip | ⟨_, eq, _⟩
        · exact ih skip
        · exact head (List.cons.inj eq).1.symm
    have ⟨accepted, folded⟩ := accepted_and_folded_of_arranged_valley_continuation first hasLeft fit
      (valleyLabels right ++ suffix) (continued right)
    let good (u : List Junction) := solveWordCached u = true ∧ FlatFoldable (Assignment.fromJunctions first u.get)
    have result : good w := by
      rw [show w = (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west]) ++
        (valleyLabels right ++ suffix) by simp [w,valley,List.append_assoc]]
      exact ⟨accepted, folded⟩
    exact ⟨fun _ => result.2, fun _ => result.1⟩
  · have factor : valley <:+: w := ⟨[], suffix, rfl⟩
    have refutes := not_flatFoldable_of_unarranged_valley_factor first left middle right hasLeft hasRight
      factor matched noRight
    exact ⟨fun accepted => ((arranged_valley_factor_of_solveWordCached accepted hasLeft hasRight factor).elim
      matched noRight).elim, fun folded => (refutes folded).elim⟩

/-- An anchored two-turn valley followed by a suffix with its west
turns before its east turns, in either traversal direction. -/
def ArrangedValleyContinuation (w : List Junction) : Prop :=
  ∃ (left middle : List Ray) (suffix : List Junction) (v : Int),
    left ≠ [] ∧ Arrangable 0 v left.reverse middle ∧ (¬ [.east, .west] <+ suffix) ∧
    let shape := (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west]) ++ suffix
    w = shape ∨ reverseWord w = shape

theorem ArrangedValleyContinuation.accepted_and_folded {w : List Junction}
    (shape : ArrangedValleyContinuation w) (first : Bool) :
    solveWordCached w = true ∧ FlatFoldable (Assignment.fromJunctions first w.get) := by
  obtain ⟨left, middle, suffix, v, hasLeft, fit, noValley, eq | eq⟩ := shape
  · subst w
    exact accepted_and_folded_of_arranged_valley_continuation first hasLeft fit suffix noValley
  · have result := accepted_and_folded_of_arranged_valley_continuation first hasLeft fit suffix noValley
    rw [← eq] at result
    exact ⟨(solveWordCached_reverseWord w).symm.trans result.1,
      (flatFoldable_iff_reverseWord first w).mpr result.2⟩

end MapFolding.GluingCandidate
