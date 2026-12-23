import MapFolding.NorthCompletenessReduction
import MapFolding.ExteriorFloorReturnCases

/-! Use the shorter-word induction in the earlier-floor return branch. -/

namespace MapFolding.GluingCandidate

/-- The remaining north-opening cases after classifying the earlier
exterior floor, including the outcome of its return shortcut. -/
def RemainingNorthCompletenessAfterExteriorFloorReturns : Prop :=
  RemainingNorthAfterProjectedTerminalWith (fun w =>
    ¬ (MatchedTerminalDeparture w ∨ MatchedTerminalDeparture (reverseWord w)) →
    ¬ (HasInsertionOfVisibleRays w ∨ HasInsertionOfVisibleRays (reverseWord w)) →
    ((UnmarkedAscentFourTurnValley w ∨ UnmarkedAscentFourTurnValley (reverseWord w)) →
      UnmarkedAscentExteriorFloorCases w ∨ UnmarkedAscentExteriorFloorCases (reverseWord w)) →
    FlatFoldable (Assignment.fromJunctions false w.get) → solveWordCached w = true)

theorem solveAssignment_complete_iff_remaining_north_cases_after_exterior_floor_returns :
    (∀ {n : Nat} (mv : Assignment (n + 1)), FlatFoldable mv → solveAssignment mv = true) ↔
      RemainingNorthCompletenessAfterExteriorFloorReturns := by
  constructor
  · intro complete w
    repeat intro
    exact (solveAssignment_complete_iff_north_endpoint_with_east_before_west.mp complete) w
      (by assumption) (by assumption) (by assumption) (by assumption)
  · intro complete
    apply solveAssignment_complete_iff_remaining_north_cases_after_exterior_terminal_projections.mpr
    intro w len obs chains turns cont splice alt right nested pairs unarranged rejected count adjusted
      reduced long separated highest smaller head last valley double pattern many larger leading
      alternating westEastWestEast triple combined reflected balancedReflect nestedFloor insideFloor terminal
      confined projected balancedInsertion split opening openingBack departure stops folded
    by_cases accepted : solveWordCached w = true
    · exact accepted
    have casesOfValley (shape : UnmarkedAscentFourTurnValley w ∨ UnmarkedAscentFourTurnValley (reverseWord w)) :
        UnmarkedAscentExteriorFloorCases w ∨ UnmarkedAscentExteriorFloorCases (reverseWord w) := by
      rcases stops shape with forward | backward
      · exact Or.inl (forward.floorCases smaller (fun _ matchShape => accepted matchShape.accepted))
      · have rejectedBack : solveWordCached (reverseWord w) ≠ true := by rwa [solveWordCached_reverseWord]
        exact Or.inr (backward.floorCases
          (fun v len folded => smaller v (by simpa only [reverseWord_length] using len) folded)
          (fun _ matchShape => rejectedBack matchShape.accepted))
    have noVisibleExpansion : ¬ (HasInsertionOfVisibleRays w ∨ HasInsertionOfVisibleRays (reverseWord w)) :=
      fun expanded => accepted (HasInsertionOfVisibleRays.accepted_either_direction expanded)
    exact complete w len obs chains turns cont splice alt right nested pairs unarranged rejected count adjusted
      reduced long separated highest smaller head last valley double pattern many larger leading
      alternating westEastWestEast triple combined reflected balancedReflect nestedFloor insideFloor terminal
      confined projected balancedInsertion split opening openingBack departure noVisibleExpansion casesOfValley folded

theorem solveAssignment_correct_of_remaining_ceiling_and_exterior_floor_cases
    (orders : ComponentAssembly.RemainingHighestGapOrdersAfterPairedCaps)
    (complete : RemainingNorthCompletenessAfterExteriorFloorReturns)
    {n : Nat} (mv : Assignment (n + 1)) :
    solveAssignment mv = true ↔ FlatFoldable mv :=
  ⟨ComponentAssembly.solveAssignment_sound_of_compatible_drawing_orders
      (ComponentAssembly.compatibleDrawingOrders_of_remaining_highest_gaps_after_paired_caps orders) mv,
    solveAssignment_complete_iff_remaining_north_cases_after_exterior_floor_returns.mpr complete mv⟩

end MapFolding.GluingCandidate
