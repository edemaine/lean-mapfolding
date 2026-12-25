import MapFolding.NorthExteriorFloorReduction
import MapFolding.PackedRayCount

/-! Combine the geometric restrictions on a minimum-split stack with
the earlier reductions by word shape and induction on shorter words. -/

namespace MapFolding.GluingCandidate

open RayDiagram.Sweep.Packed

/-- A remaining case supplies a stack with a divided innermost branch.
The word test can be applied without constructing a stack. -/
def RemainingNorthAfterForks : Prop :=
  RemainingNorthAfterProjectedTerminalWith (fun w =>
    ¬ (MatchedTerminalDeparture w ∨ MatchedTerminalDeparture (reverseWord w)) →
    ¬ (HasInsertionOfVisibleRays w ∨ HasInsertionOfVisibleRays (reverseWord w)) →
    ((UnmarkedAscentFourTurnValley w ∨ UnmarkedAscentFourTurnValley (reverseWord w)) →
      UnmarkedAscentExteriorFloorCases w ∨ UnmarkedAscentExteriorFloorCases (reverseWord w)) →
    ForkPattern w →
    ∀ s : TunnelWallOrder false w.get, FewestSplits s → MinimalContainments s →
      ∀ g t j v, Branch s g → Divided s g t → Ends j g v → DeepFork s j →
        solveWordCached w = true)

theorem solveAssignment_complete_iff_remaining_north_after_forks :
    (∀ {n : Nat} (mv : Assignment (n + 1)), FlatFoldable mv → solveAssignment mv = true) ↔
      RemainingNorthAfterForks := by
  constructor
  · intro complete w
    repeat intro
    apply (solveAssignment_complete_iff_north_endpoint_with_east_before_west.mp complete)
      w (by assumption) (by assumption) (by assumption)
    apply (flatFoldable_iff_tunnelWallOrder false w.get).mpr
    exact ⟨by assumption⟩
  · intro complete
    apply solveAssignment_complete_iff_remaining_north_cases_after_exterior_floor_returns.mpr
    intro w len obs chains turns cont splice alt right nested pairs unarranged rejected count adjusted
      reduced long separated highest smaller head last valley double pattern many larger leading
      alternating westEastWestEast triple combined reflected balancedReflect nestedFloor insideFloor terminal
      confined projected balancedInsertion split opening openingBack departure visible floor folded
    obtain ⟨old⟩ := (flatFoldable_iff_tunnelWallOrder false w.get).mp folded
    have start : w.head?.any Junction.switchWalls = true := by rw [head]; rfl
    obtain ⟨s,minim,small⟩ := minimum_exists old
    by_cases free : ForkFree s
    · exact (small.reduced.spans free (supported_of_no_EW s start last separated)).solve
    obtain ⟨z,best,red,g,t,j,v,h,div,e,deep⟩ :=
      divided_exists minim small (supported_of_no_EW s start last separated) free
    exact complete w len obs chains turns cont splice alt right nested pairs unarranged rejected count adjusted
      reduced long separated highest smaller head last valley double pattern many larger leading
      alternating westEastWestEast triple combined reflected balancedReflect nestedFloor insideFloor terminal
      confined projected balancedInsertion split opening openingBack departure visible floor
      (deep.pattern best red.reduced) z best red g t j v h div e deep

end MapFolding.GluingCandidate
