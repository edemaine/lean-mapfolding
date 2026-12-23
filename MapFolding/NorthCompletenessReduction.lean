import MapFolding.UnmarkedAscentExteriorCompleteness
import MapFolding.FiveRayCompleteness
import MapFolding.ProjectedTerminalCompleteness

/-! Reduce north-opening completeness by covering fully projected terminal descents. -/

namespace MapFolding.GluingCandidate

/-- The north-opening hypotheses after excluding the projected terminal families. -/
def RemainingNorthAfterProjectedTerminalWith (conclusion : List Junction → Prop) : Prop :=
  RemainingNorthCompletenessWith (fun w =>
    ¬ (DoubleDescentValleyTail w ∨ DoubleDescentValleyTail (reverseWord w)) →
    ¬ DoubleDescentFourTurns w →
    3 < (w.filter (fun j => !j.switchWalls)).length →
    6 < (w.filter Junction.switchWalls).length →
    ¬ (DoubleDescentAscentDescent w ∨ DoubleDescentAscentDescent (reverseWord w)) →
    ¬ AlternatingFourTurnValley w →
    ¬ WestEastWestEastValley w →
    ¬ (MatchedTripleDescentValley w ∨ MatchedTripleDescentValley (reverseWord w)) →
    ¬ (CombinedTripleDescentFloor w ∨ CombinedTripleDescentFloor (reverseWord w)) →
    ¬ (ReflectedTurnSuffix w ∨ ReflectedTurnSuffix (reverseWord w)) →
    ¬ (BalancedReflectedWestSuffix w ∨ BalancedReflectedWestSuffix (reverseWord w)) →
    ¬ (NestedFloorDescent w ∨ NestedFloorDescent (reverseWord w)) →
    ¬ (DescentWithinFloorWindow w ∨ DescentWithinFloorWindow (reverseWord w)) →
    ¬ (UnmarkedAscentTerminalDescentValley w ∨ UnmarkedAscentTerminalDescentValley (reverseWord w)) →
    ¬ (UnmarkedAscentConfinedTerminalDescent w ∨ UnmarkedAscentConfinedTerminalDescent (reverseWord w)) →
    ¬ (UnmarkedAscentProjectedTerminalDescent w ∨ UnmarkedAscentProjectedTerminalDescent (reverseWord w)) →
    ¬ (HasBalancedInsertionAtUnconstrainedGap w ∨ HasBalancedInsertionAtUnconstrainedGap (reverseWord w)) →
    ¬ HasClearFinishSplice w →
    WestLeadingValleyOpeningMatches w →
    WestLeadingValleyOpeningMatches (reverseWord w) →
    conclusion w)

/-- The north-opening cases remaining after the exposed splits and fully projected terminal descents. -/
def RemainingNorthCompletenessAfterProjectedTerminalDescents : Prop :=
  RemainingNorthAfterProjectedTerminalWith (fun w =>
    FlatFoldable (Assignment.fromJunctions false w.get) → solveWordCached w = true)

theorem solveAssignment_complete_iff_remaining_north_cases_after_projected_terminal_descents :
    (∀ {n : Nat} (mv : Assignment (n + 1)), FlatFoldable mv → solveAssignment mv = true) ↔
      RemainingNorthCompletenessAfterProjectedTerminalDescents := by
  constructor
  · intro complete w
    repeat intro
    exact (solveAssignment_complete_iff_north_endpoint_with_east_before_west.mp complete) w
      (by assumption) (by assumption) (by assumption) (by assumption)
  · intro complete
    apply solveAssignment_complete_iff_remaining_north_cases_after_exposed_splits.mpr
    intro w len obs chains turns cont splice alt right nested pairs unarranged rejected count adjusted
      reduced long separated highest smaller head last valley double pattern many larger leading
      alternating westEastWestEast triple combined reflected balancedReflect nestedFloor insideFloor terminal
      confined balancedInsertion split opening openingBack folded
    by_cases projected : UnmarkedAscentProjectedTerminalDescent w ∨
        UnmarkedAscentProjectedTerminalDescent (reverseWord w)
    · exact UnmarkedAscentProjectedTerminalDescent.accepted_either_direction projected
    exact complete w len obs chains turns cont splice alt right nested pairs unarranged rejected count adjusted
      reduced long separated highest smaller head last valley double pattern many larger leading
      alternating westEastWestEast triple combined reflected balancedReflect nestedFloor insideFloor terminal
      confined projected balancedInsertion split opening openingBack folded

theorem solveAssignment_correct_of_remaining_ceiling_and_projected_terminal_cases
    (orders : ComponentAssembly.RemainingHighestGapOrdersAfterPairedCaps)
    (complete : RemainingNorthCompletenessAfterProjectedTerminalDescents)
    {n : Nat} (mv : Assignment (n + 1)) :
    solveAssignment mv = true ↔ FlatFoldable mv :=
  ⟨ComponentAssembly.solveAssignment_sound_of_compatible_drawing_orders
      (ComponentAssembly.compatibleDrawingOrders_of_remaining_highest_gaps_after_paired_caps orders) mv,
    solveAssignment_complete_iff_remaining_north_cases_after_projected_terminal_descents.mpr complete mv⟩

/-- The north-opening cases remaining after the terminal departures
whose inner and exterior floor matches are both available. -/
def RemainingNorthCompletenessAfterMatchedTerminalDepartures : Prop :=
  RemainingNorthAfterProjectedTerminalWith (fun w =>
    ¬ (MatchedTerminalDeparture w ∨ MatchedTerminalDeparture (reverseWord w)) →
    FlatFoldable (Assignment.fromJunctions false w.get) → solveWordCached w = true)

theorem solveAssignment_complete_iff_remaining_north_cases_after_matched_terminal_departures :
    (∀ {n : Nat} (mv : Assignment (n + 1)), FlatFoldable mv → solveAssignment mv = true) ↔
      RemainingNorthCompletenessAfterMatchedTerminalDepartures := by
  constructor
  · intro complete w
    repeat intro
    exact (solveAssignment_complete_iff_north_endpoint_with_east_before_west.mp complete) w
      (by assumption) (by assumption) (by assumption) (by assumption)
  · intro complete
    apply solveAssignment_complete_iff_remaining_north_cases_after_projected_terminal_descents.mpr
    intro w len obs chains turns cont splice alt right nested pairs unarranged rejected count adjusted
      reduced long separated highest smaller head last valley double pattern many larger leading
      alternating westEastWestEast triple combined reflected balancedReflect nestedFloor insideFloor terminal
      confined projected balancedInsertion split opening openingBack folded
    by_cases departure : MatchedTerminalDeparture w ∨ MatchedTerminalDeparture (reverseWord w)
    · exact MatchedTerminalDeparture.accepted_either_direction departure
    exact complete w len obs chains turns cont splice alt right nested pairs unarranged rejected count adjusted
      reduced long separated highest smaller head last valley double pattern many larger leading
      alternating westEastWestEast triple combined reflected balancedReflect nestedFloor insideFloor terminal
      confined projected balancedInsertion split opening openingBack departure folded

theorem solveAssignment_correct_of_remaining_ceiling_and_matched_terminal_departures
    (orders : ComponentAssembly.RemainingHighestGapOrdersAfterPairedCaps)
    (complete : RemainingNorthCompletenessAfterMatchedTerminalDepartures)
    {n : Nat} (mv : Assignment (n + 1)) :
    solveAssignment mv = true ↔ FlatFoldable mv :=
  ⟨ComponentAssembly.solveAssignment_sound_of_compatible_drawing_orders
      (ComponentAssembly.compatibleDrawingOrders_of_remaining_highest_gaps_after_paired_caps orders) mv,
    solveAssignment_complete_iff_remaining_north_cases_after_matched_terminal_departures.mpr complete mv⟩

/-- For a remaining unmarked-ascent valley, the exterior floor finishes
before reaching the terminal end or returns across the departure. -/
def RemainingNorthCompletenessAfterExteriorTerminalProjections : Prop :=
  RemainingNorthAfterProjectedTerminalWith (fun w =>
    ¬ (MatchedTerminalDeparture w ∨ MatchedTerminalDeparture (reverseWord w)) →
    ((UnmarkedAscentFourTurnValley w ∨ UnmarkedAscentFourTurnValley (reverseWord w)) →
      UnmarkedAscentExteriorStop w ∨ UnmarkedAscentExteriorStop (reverseWord w)) →
    FlatFoldable (Assignment.fromJunctions false w.get) → solveWordCached w = true)

theorem solveAssignment_complete_iff_remaining_north_cases_after_exterior_terminal_projections :
    (∀ {n : Nat} (mv : Assignment (n + 1)), FlatFoldable mv → solveAssignment mv = true) ↔
      RemainingNorthCompletenessAfterExteriorTerminalProjections := by
  constructor
  · intro complete w
    repeat intro
    exact (solveAssignment_complete_iff_north_endpoint_with_east_before_west.mp complete) w
      (by assumption) (by assumption) (by assumption) (by assumption)
  · intro complete
    apply solveAssignment_complete_iff_remaining_north_cases_after_matched_terminal_departures.mpr
    intro w len obs chains turns cont splice alt right nested pairs unarranged rejected count adjusted
      reduced long separated highest smaller head last valley double pattern many larger leading
      alternating westEastWestEast triple combined reflected balancedReflect nestedFloor insideFloor terminal
      confined projected balancedInsertion split opening openingBack departure folded
    by_contra rejectedWord
    have stops := fun shape =>
      UnmarkedAscentFourTurnValley.exterior_stop_either_direction_of_rejected shape folded rejectedWord
    exact rejectedWord (complete w len obs chains turns cont splice alt right nested pairs unarranged rejected
      count adjusted reduced long separated highest smaller head last valley double pattern many larger leading
      alternating westEastWestEast triple combined reflected balancedReflect nestedFloor insideFloor terminal
      confined projected balancedInsertion split opening openingBack departure stops folded)

theorem solveAssignment_correct_of_remaining_ceiling_and_exterior_terminal_cases
    (orders : ComponentAssembly.RemainingHighestGapOrdersAfterPairedCaps)
    (complete : RemainingNorthCompletenessAfterExteriorTerminalProjections)
    {n : Nat} (mv : Assignment (n + 1)) :
    solveAssignment mv = true ↔ FlatFoldable mv :=
  ⟨ComponentAssembly.solveAssignment_sound_of_compatible_drawing_orders
      (ComponentAssembly.compatibleDrawingOrders_of_remaining_highest_gaps_after_paired_caps orders) mv,
    solveAssignment_complete_iff_remaining_north_cases_after_exterior_terminal_projections.mpr complete mv⟩

end MapFolding.GluingCandidate
