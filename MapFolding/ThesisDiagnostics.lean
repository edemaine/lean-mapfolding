import MapFolding.RayDiagram

/-! Moving the start of ENWS past the lower N repairs Figure 2-8 of
Morgan's thesis. The last two examples check the intended injective
matching of Appendix A at zero boundary differences. -/

namespace MapFolding.ThesisDiagnostics

open RayDiagram RayMatching

private def firstRun (x : Nat) : Run := ⟨x, 4, 1, []⟩
private def lastRun : Run := ⟨0, 6, 2, [(5, .south)]⟩

/-- The starting point is the only parameter. The N stays at 2 and the S at 5. -/
def enwsDiagram (x : Nat) : List Run :=
  [firstRun x, ⟨4, 0, 0, [(2, .north)]⟩, lastRun]

/-- The first gap is covered for both starts. The last run always
overhangs the east turn before reaching the S. -/
theorem enws_common_checks (x : Nat) (h : x = 1 ∨ x = 3) :
    word (enwsDiagram x) = [.east, .north, .west, .south] ∧
    simpleCenterline (enwsDiagram x) = true ∧
    matchingRays (enwsDiagram x) = true ∧
    constrained (enwsDiagram x) (firstRun x) x 4 = true ∧
    constrained (enwsDiagram x) lastRun 0 5 = false := by
  rcases h with rfl | rfl <;> decide

/-- Only the earlier start sees the unpaired marker in its first gap. -/
theorem enws_change_start :
    visibleBalance (enwsDiagram 1) (firstRun 1) 1 4 = 1 ∧
    check (enwsDiagram 1) = false ∧
    visibleBalance (enwsDiagram 3) (firstRun 3) 3 4 = 0 ∧
    check (enwsDiagram 3) = true := by
  decide

theorem arrangable_north_north : Arrangable 0 0 [.north] [.north] :=
  (RayMatching.check_iff 0 0 [.north] [.north]).mp (by decide)

theorem not_arrangable_nn_ns : ¬ Arrangable 0 0 [.north, .north] [.north, .south] := by
  rw [← RayMatching.check_iff]
  decide

end MapFolding.ThesisDiagnostics
