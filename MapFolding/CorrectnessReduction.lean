import MapFolding.TurnSweepAssembly
import MapFolding.EvenDescentValley
import MapFolding.RayTurnSubdivision
import MapFolding.RayReflection
import MapFolding.SixJunctions
import MapFolding.CeilingCutPorts
import MapFolding.TurnContraction
import MapFolding.AlternatingRayReduction

namespace MapFolding.GluingCandidate

open ComponentAssembly List

/-- The gluing search accepts exactly the words with a geometrically
valid indexed drawing whose covered gaps have zero signed visibility. -/
theorem solveWordCached_iff_indexed_balance (w : List Junction) :
    solveWordCached w = true ↔
      ∃ (x : WordPoint w → Nat) (height : RunIndex w → Nat),
        RayDiagram.WordDrawingOrder x height ∧ Function.Injective height ∧
        (∀ {s t}, IsStation w s → x s = x t → s = t) ∧
        RayDiagram.GeometryValid (RayDiagram.drawWord x height) ∧
        ∀ g : Fin (w.length + 1), RayFaceAccounting.GapCovered x height g →
          RayFaceAccounting.indexedVisibleBalance x height g = 0 := by
  rw [AcceptedGap.solveWordCached_iff_indexed_diagram]
  constructor
  · rintro ⟨x, height, order, injective, stations, checked⟩
    exact ⟨x, height, order, injective, stations,
      (RayFaceAccounting.check_iff_indexed_balance order injective).mp checked⟩
  · rintro ⟨x, height, order, injective, stations, geometry, balances⟩
    exact ⟨x, height, order, injective, stations,
      (RayFaceAccounting.check_iff_indexed_balance order injective).mpr ⟨geometry, balances⟩⟩

/-- Words obtained from an accepted short word by subdividing turns. -/
def AcceptedShortTurnExpansion (w : List Junction) : Prop :=
  ∃ seed : List Junction, seed.length ≤ 6 ∧ solveWordCached seed = true ∧ TurnSubdivision.Expands seed w

theorem AcceptedShortTurnExpansion.accepted_and_folded {w : List Junction}
    (expansion : AcceptedShortTurnExpansion w) :
    solveWordCached w = true ∧ FlatFoldable (Assignment.fromJunctions false w.get) := by
  obtain ⟨seed, short, accepted, expanded⟩ := expansion
  exact ⟨solveWordCached_of_turn_expansion expanded accepted,
    expanded.flatFoldable false ((solveWordCached_iff_flatFoldable_of_length_le_six seed short).mp accepted)⟩

/-- Every accepted word containing three consecutive equal turns has a
checked drawing in which those turns can be contracted in an isolated span. -/
theorem hasIsolatedTurnChain_of_accepted_of_not_reduced {w : List Junction}
    (accepted : solveWordCached w = true) (notReduced : ¬ TurnContraction.IsReduced w) :
    RayDiagram.HasIsolatedTurnChain w := by
  obtain ⟨leading, trailing, turn, isTurn, rfl⟩ := not_not.mp notReduced
  apply (hasIsolatedTurnChain_iff_accepted_contraction _).mpr
  exact ⟨leading, trailing, turn, isTurn, rfl,
    (solveWordCached_triple_turn_iff leading trailing turn isTurn).mp accepted⟩

/-- The remaining completeness case after contracting equal turn triples
and sufficiently long alternating ray runs. -/
def RemainingNorthCompleteness : Prop :=
    (∀ w : List Junction, 6 < w.length → ¬ KnownValleyObstruction w → ¬ RayBoundedTurnChains w →
      TurnContraction.IsReduced w → ¬ HasLongAlternatingRayRun w →
      w.head? = some .north →
      w.getLast?.any Junction.switchWalls = true → [.east, .west] <+ w →
      FlatFoldable (Assignment.fromJunctions false w.get) → solveWordCached w = true)

theorem solveAssignment_complete_iff_no_long_alternating_runs :
    (∀ {n : Nat} (mv : Assignment (n + 1)), FlatFoldable mv → solveAssignment mv = true) ↔
    RemainingNorthCompleteness := by
  rw [solveAssignment_complete_iff_north_endpoint_with_east_before_west]
  constructor
  · intro complete w _ _ _ _ _
    exact complete w
  · intro complete w
    induction w using (measure (fun w : List Junction => w.length)).wf.induction with
    | h w ih =>
      intro firstNorth lastRay eastBeforeWest folded
      by_cases reduced : TurnContraction.IsReduced w
      · by_cases length : w.length ≤ 6
        · exact (solveWordCached_iff_flatFoldable_of_length_le_six w length).mpr folded
        · by_cases descent : RayBoundedTurnChains w
          · exact (descent.solver_correct false).mpr folded
          · by_cases alternating : HasLongAlternatingRayRun w
            · obtain ⟨short, smaller, head, last, contracted, lift⟩ := alternating.exists_shorter lastRay folded
              apply lift
              by_cases valley : [.east, .west] <+ short
              · exact ih short smaller (head.trans firstNorth) last valley contracted
              · exact solveWordCached_of_no_east_before_west valley
            · exact complete w (Nat.lt_of_not_ge length)
                (fun obstruction => obstruction.not_flatFoldable false folded) descent reduced alternating
                firstNorth lastRay eastBeforeWest folded
      · obtain ⟨leading, trailing, turn, isTurn, rfl⟩ := not_not.mp reduced
        let short := leading ++ turn :: trailing
        have contracted : FlatFoldable (Assignment.fromJunctions false short.get) :=
          TurnContraction.flatFoldable_contract false leading trailing turn isTurn folded
        have shortAccepted : solveWordCached short = true := by
          by_cases valley : [.east, .west] <+ short
          · have shorter : short.length < (leading ++ turn :: turn :: turn :: trailing).length := by
              simp [short]
            have head : short.head? = some .north := by
              cases leading <;> simpa [short] using firstNorth
            have last : short.getLast?.any Junction.switchWalls = true := by
              cases trailing <;> simpa [short, List.getLast?_append] using lastRay
            exact ih short shorter head last valley contracted
          · exact solveWordCached_of_no_east_before_west valley
        exact solveWordCached_triple_turn leading trailing turn isTurn shortAccepted

/-- Completeness reduces to long reduced words with a north opening,
a ray at the other endpoint, and an east turn before a west turn. -/
theorem solveAssignment_complete_iff_remaining_north_cases :
    (∀ {n : Nat} (mv : Assignment (n + 1)), FlatFoldable mv → solveAssignment mv = true) ↔
    (∀ w : List Junction, 6 < w.length → ¬ KnownValleyObstruction w → ¬ RayBoundedTurnChains w →
      TurnContraction.IsReduced w → w.head? = some .north →
      w.getLast?.any Junction.switchWalls = true → [.east, .west] <+ w →
      FlatFoldable (Assignment.fromJunctions false w.get) → solveWordCached w = true) := by
  constructor
  · intro complete w _ _ _ _
    exact (solveAssignment_complete_iff_north_endpoint_with_east_before_west.mp complete) w
  · intro complete
    apply solveAssignment_complete_iff_no_long_alternating_runs.mpr
    intro w length unobstructed notDescent reduced _
    exact complete w length unobstructed notDescent reduced

/-- Soundness for a checked word whose unresolved component still
contains an internal ray. -/
def RemainingComponentSoundnessAt (w : List Junction) : Prop :=
    TurnContraction.IsReduced w → ¬ KnownValleyObstruction w →
      (∀ leading core trailing : List Junction, w = leading ++ (core ++ trailing) →
        (∀ j ∈ leading, j = .east ∨ j = .west) → (∀ j ∈ trailing, j = .east ∨ j = .west) →
        6 < core.length ∧ [.east, .west] <+ core ∧ ¬ RayBoundedTurnChains core ∧
          ¬ AcceptedShortTurnExpansion core) →
      ∀ (x : WordPoint w → Nat) (height : RunIndex w → Nat)
        (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height),
        ∀ (stations : ∀ {s t}, IsStation w s → x s = x t → s = t)
          (checked : RayDiagram.check (RayDiagram.drawWord x height) = true) (blocks : Blocks false x),
          (∀ a b : Gap w, blocks.index a = blocks.index b ↔
            RayDiagram.Segment.topComponent checked (RayFaceAccounting.gapSegment order injective a) =
              RayDiagram.Segment.topComponent checked (RayFaceAccounting.gapSegment order injective b)) →
          (∃ i, 4 < (blocks.columns i).card ∧ blocks.HasTwoDisjointPairs i ∧
            ¬ blocks.HasLocalOrderWithOppositeInterfaces height i ∧
            ¬ blocks.InternalTurns i ∧
            ¬ blocks.HasCeilingOverSingleLowerRun height i ∧
            ¬ blocks.HasUncoveredTwoRunCeiling height i ∧
            ¬ Nonempty (blocks.UncoveredChainCeiling i order injective stations checked) ∧
            ¬ Nonempty (blocks.CutFreeUncoveredCeiling i order injective) ∧
            ¬ Nonempty (blocks.SpanningCoveredCeiling i order injective stations checked)) →
          FlatFoldable (Assignment.fromJunctions false w.get)

def RemainingComponentSoundness : Prop := ∀ w, RemainingComponentSoundnessAt w

/-- Soundness reduces to the unresolved components of words without a
sufficiently long alternating run. -/
theorem solveAssignment_sound_iff_no_long_alternating_runs :
    (∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true → FlatFoldable mv) ↔
    (∀ w, ¬ HasLongAlternatingRayRun w → RemainingComponentSoundnessAt w) := by
  constructor
  · intro sound w _ _ _ _ x height order injective stations checked _ _ _
    exact (solveAssignment_sound_iff_word.mp sound) w
      ((AcceptedGap.solveWordCached_iff_indexed_diagram w).mpr
        ⟨x, height, order, injective, stations, checked⟩)
  · intro sound
    apply solveAssignment_sound_iff_word.mpr
    intro w
    induction w using (measure (fun w : List Junction => w.length)).wf.induction with
    | h w ih =>
      intro accepted
      by_cases alternating : HasLongAlternatingRayRun w
      · obtain ⟨short, smaller, solver, stack⟩ := alternating.exists_shorter_equivalent false
        exact stack.mpr (ih short smaller (solver.mp accepted))
      · by_cases isolated : RayDiagram.HasIsolatedTurnChain w
        · obtain ⟨leading, trailing, turn, isTurn, long, shortAccepted⟩ :=
            (hasIsolatedTurnChain_iff_accepted_contraction w).mp isolated
          let short := leading ++ turn :: trailing
          have smaller : short.length < w.length := by rw [long]; simp [short]
          rw [long]
          exact TurnSubdivision.flatFoldable_triple_turn false leading trailing turn isTurn
            (ih short smaller shortAccepted)
        · apply flatFoldable_of_opposite_interface_component_soundness w accepted
          intro x height order injective stations checked blocks top unresolved
          by_cases simple : ∃ leading core trailing : List Junction, w = leading ++ (core ++ trailing) ∧
              (∀ j ∈ leading, j = .east ∨ j = .west) ∧ (∀ j ∈ trailing, j = .east ∨ j = .west) ∧
              (core.length ≤ 6 ∨ (¬ [.east, .west] <+ core) ∨ RayBoundedTurnChains core ∨
                AcceptedShortTurnExpansion core)
          · obtain ⟨leading, core, trailing, rfl, leftTurns, rightTurns, length | peak | descent | expanded⟩ := simple
            · exact (solveWordCached_iff_flatFoldable_of_core_length_le_six
                leading core trailing length leftTurns rightTurns).mp accepted
            · exact (solveWordCached_iff_flatFoldable_of_peak_core
                false leading core trailing leftTurns rightTurns peak).mp accepted
            · exact (solveWordCached_iff_flatFoldable_of_turn_chains_core
                false leading core trailing leftTurns rightTurns descent).mp accepted
            · rw [flatFoldable_iff_prepend_terminal_turns false leading (core ++ trailing) leftTurns,
                flatFoldable_iff_append_terminal_turns false core trailing rightTurns]
              exact expanded.accepted_and_folded.2
          · have reduced : TurnContraction.IsReduced w := not_not.mp fun unreduced =>
              isolated (hasIsolatedTurnChain_of_accepted_of_not_reduced accepted unreduced)
            obtain ⟨i, large, pairs, missing⟩ := unresolved
            have obstruction : ¬ blocks.InternalTurns i := fun turns =>
              missing ((blocks.hasLocalOrderWithTerminalRays_of_internal_turns
                order injective stations checked turns).withOppositeInterfaces blocks
                  order injective stations checked)
            have five : 4 < (blocks.columns i).card := by
              by_contra! small
              exact missing (blocks.hasLocalOrderWithOppositeInterfaces_of_four_gaps
                order injective stations checked top (by omega) pairs obstruction)
            have multipleLowerRuns : ¬ blocks.HasCeilingOverSingleLowerRun height i := fun shape =>
              missing (blocks.hasLocalOrderWithOppositeInterfaces_of_single_lower_run
                order injective stations checked top shape)
            have lacksTwoRunAssembly : ¬ blocks.HasUncoveredTwoRunCeiling height i := fun shape =>
              missing (blocks.hasLocalOrderWithOppositeInterfaces_of_uncovered_two_run_ceiling
                order injective stations checked shape)
            have lacksUncoveredChainAssembly :
                ¬ Nonempty (blocks.UncoveredChainCeiling i order injective stations checked) :=
              fun ⟨cert⟩ => missing (cert.withOppositeInterfaces top)
            have lacksCutFreeAssembly : ¬ Nonempty (blocks.CutFreeUncoveredCeiling i order injective) :=
              fun ⟨cert⟩ => missing (cert.withOppositeInterfaces stations checked top)
            have lacksSpanningAssembly :
                ¬ Nonempty (blocks.SpanningCoveredCeiling i order injective stations checked) :=
              fun ⟨cert⟩ => missing (cert.withOppositeInterfaces blocks order injective stations checked)
            apply sound w alternating reduced ?_ ?_ x height order injective stations checked blocks top
              ⟨i, five, pairs, missing, obstruction, multipleLowerRuns, lacksTwoRunAssembly,
                lacksUncoveredChainAssembly, lacksCutFreeAssembly, lacksSpanningAssembly⟩
            · intro bad
              exact Bool.noConfusion (accepted.symm.trans bad.solveWordCached_eq_false)
            · intro leading core trailing reads leftTurns rightTurns
              have long := fun small => simple ⟨leading, core, trailing, reads, leftTurns, rightTurns, Or.inl small⟩
              have valley := fun missing => simple
                ⟨leading, core, trailing, reads, leftTurns, rightTurns, Or.inr (Or.inl missing)⟩
              have descent := fun occurs => simple
                ⟨leading, core, trailing, reads, leftTurns, rightTurns, Or.inr (Or.inr (Or.inl occurs))⟩
              have expansion := fun expanded => simple
                ⟨leading, core, trailing, reads, leftTurns, rightTurns, Or.inr (Or.inr (Or.inr expanded))⟩
              exact ⟨Nat.lt_of_not_ge long, not_not.mp valley, descent, expansion⟩

/-- Full correctness reduces to two cases on reduced words. Soundness
requires a large unresolved component with an internal ray.
Completeness requires a long unobstructed word with ray endpoints.
Both cases require an east turn before a west turn. -/
theorem solveAssignment_correct_iff_remaining_cases :
    (∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true ↔ FlatFoldable mv) ↔
    RemainingComponentSoundness ∧
    (∀ w : List Junction, 6 < w.length → ¬ KnownValleyObstruction w → ¬ RayBoundedTurnChains w →
      TurnContraction.IsReduced w → w.head?.any Junction.switchWalls = true →
      w.getLast?.any Junction.switchWalls = true →
      [.east, .west] <+ w → FlatFoldable (Assignment.fromJunctions false w.get) →
      solveWordCached w = true) := by
  constructor
  · intro correct
    refine ⟨?_, ?_⟩
    · intro w _ _ _ x height order injective stations checked _ _ _
      exact (solveAssignment_sound_iff_word.mp fun mv => (correct mv).mp) w
        ((AcceptedGap.solveWordCached_iff_indexed_diagram w).mpr
          ⟨x, height, order, injective, stations, checked⟩)
    · intro w _ _ _ _
      exact (solveAssignment_complete_iff_ray_endpoints_with_east_before_west.mp
        (fun mv => (correct mv).mpr)) w
  · rintro ⟨sound, complete⟩ n mv
    refine ⟨?_, ?_⟩
    · exact solveAssignment_sound_iff_no_long_alternating_runs.mpr (fun w _ => sound w) mv
    · apply solveAssignment_complete_iff_remaining_north_cases.mpr ?_ mv
      intro w long noObstruction noValley reduced north
      exact complete w long noObstruction noValley reduced (by simp [north, Junction.switchWalls])

/-- Full correctness reduces to soundness and completeness for words
without a sufficiently long alternating ray run. -/
theorem solveAssignment_correct_iff_no_long_alternating_runs :
    (∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true ↔ FlatFoldable mv) ↔
    (∀ w, ¬ HasLongAlternatingRayRun w → RemainingComponentSoundnessAt w) ∧
      RemainingNorthCompleteness := by
  constructor
  · intro correct
    exact ⟨solveAssignment_sound_iff_no_long_alternating_runs.mp (fun mv => (correct mv).mp),
      solveAssignment_complete_iff_no_long_alternating_runs.mp (fun mv => (correct mv).mpr)⟩
  · rintro ⟨sound, complete⟩ n mv
    exact ⟨solveAssignment_sound_iff_no_long_alternating_runs.mpr sound mv,
      solveAssignment_complete_iff_no_long_alternating_runs.mpr complete mv⟩

/-- Full correctness is equivalent to correctness on words with no
triple turn and existence of an isolated triple in every accepted word
that contains one. -/
theorem solveAssignment_correct_iff_reduced_and_isolation :
    (∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true ↔ FlatFoldable mv) ↔
    (∀ w : List Junction, TurnContraction.IsReduced w →
      (solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions false w.get))) ∧
    (∀ w : List Junction, solveWordCached w = true → ¬ TurnContraction.IsReduced w →
      RayDiagram.HasIsolatedTurnChain w) := by
  constructor
  · intro all
    have words (w : List Junction) :
        solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions false w.get) := by
      simpa [solveAssignment, List.map_get_finRange] using all (Assignment.fromJunctions false w.get)
    exact ⟨fun w _ => words w, fun _ => hasIsolatedTurnChain_of_accepted_of_not_reduced⟩
  · rintro ⟨reducedCorrect, _⟩
    apply solveAssignment_correct_iff_remaining_cases.mpr
    refine ⟨?_, ?_⟩
    · intro w reduced _ _ x height order injective stations checked _ _ _
      have accepted := (AcceptedGap.solveWordCached_iff_indexed_diagram w).mpr
        ⟨x, height, order, injective, stations, checked⟩
      exact (reducedCorrect w reduced).mp accepted
    · intro w _ _ _ reduced _ _ _ folded
      exact (reducedCorrect w reduced).mpr folded

/-- Full correctness reduces to correctness on words with no equal
triple turn. Both cached acceptance and static foldability survive
contraction and reinsertion. -/
theorem solveAssignment_correct_iff_reduced :
    (∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true ↔ FlatFoldable mv) ↔
      ∀ w : List Junction, TurnContraction.IsReduced w →
        (solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions false w.get)) := by
  rw [solveAssignment_correct_iff_reduced_and_isolation]
  exact ⟨And.left, fun reduced => ⟨reduced, fun _ => hasIsolatedTurnChain_of_accepted_of_not_reduced⟩⟩

end MapFolding.GluingCandidate
