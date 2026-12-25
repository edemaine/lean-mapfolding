import MapFolding.TurnSweepAssembly
import MapFolding.EvenDescentValley
import MapFolding.RayTurnSubdivision
import MapFolding.RayTurnPairContraction
import MapFolding.RayTurnPairInsertion
import MapFolding.RayReflection
import MapFolding.SevenJunctions
import MapFolding.FourRayCompleteness
import MapFolding.EnumeratedRayWords
import MapFolding.CeilingCutPorts
import MapFolding.TurnContraction
import MapFolding.AlternatingRayReduction
import MapFolding.ValleyTwoMiddle
import MapFolding.TwoTurnCorrectness
import MapFolding.ValleyContinuation
import MapFolding.ValleyThirdTurnStatic
import MapFolding.AnchoredValleySplice
import MapFolding.TerminalRayCeiling
import MapFolding.TerminalPruning
import MapFolding.InitialRunCeiling
import MapFolding.CapPrefix
import MapFolding.HighestGapOrders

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

/-- A word obtained by repeatedly inserting two equal turns. -/
inductive TurnPairExpansion (seed : List Junction) : List Junction → Prop where
  | refl : TurnPairExpansion seed seed
  | insert {leading trailing : List Junction} (east : Bool) :
      TurnPairExpansion seed (leading ++ trailing) →
      TurnPairExpansion seed (leading ++ (if east then Junction.east else .west) ::
        (if east then Junction.east else .west) :: trailing)

theorem TurnPairExpansion.accepted_and_folded {seed w : List Junction}
    (expansion : TurnPairExpansion seed w) (first : Bool)
    (accepted : solveWordCached seed = true)
    (folded : FlatFoldable (Assignment.fromJunctions first seed.get)) :
    solveWordCached w = true ∧ FlatFoldable (Assignment.fromJunctions first w.get) := by
  induction expansion with
  | refl => exact ⟨accepted,folded⟩
  | @insert leading trailing east _ ih =>
    exact ⟨solveWordCached_insert_turn_pair leading trailing east ih.1,
      (TurnContraction.flatFoldable_turn_pair_iff first leading trailing east).mpr ih.2⟩

/-- Pair expansions of accepted short words and accepted words with at
most two turns satisfy both the solver and the static specification. -/
def AcceptedPairExpansion (w : List Junction) : Prop :=
  ∃ seed : List Junction,
    (seed.length ≤ 6 ∨ (seed.filter (fun j => !j.switchWalls)).length ≤ 2) ∧
      solveWordCached seed = true ∧ TurnPairExpansion seed w

theorem AcceptedPairExpansion.accepted_and_folded {w : List Junction}
    (expansion : AcceptedPairExpansion w) (first : Bool) :
    solveWordCached w = true ∧ FlatFoldable (Assignment.fromJunctions first w.get) := by
  obtain ⟨seed,small,accepted,expanded⟩ := expansion
  apply expanded.accepted_and_folded first accepted
  rcases small with short | few
  · have fold := (solveWordCached_iff_flatFoldable_of_length_le_six seed short).mp accepted
    exact (flatFoldable_iff_word _ _ (Assignment.fromJunctions_decode first seed.get)).mpr fold
  · exact (solveWordCached_iff_flatFoldable_of_at_most_two_turns first seed few).mp accepted

/-- Every accepted word containing three consecutive equal turns has a
checked drawing in which those turns can be contracted in an isolated span. -/
theorem hasIsolatedTurnChain_of_accepted_of_not_reduced {w : List Junction}
    (accepted : solveWordCached w = true) (notReduced : ¬ TurnContraction.IsReduced w) :
    RayDiagram.HasIsolatedTurnChain w := by
  obtain ⟨leading, trailing, turn, isTurn, rfl⟩ := not_not.mp notReduced
  apply (hasIsolatedTurnChain_iff_accepted_contraction _).mpr
  exact ⟨leading, trailing, turn, isTurn, rfl,
    (solveWordCached_triple_turn_iff leading trailing turn isTurn).mp accepted⟩

private def valleyRayLabel (ray : RayMatching.Ray) : Junction :=
  if ray = .north then .north else .south

private theorem valleyRayLabel_isRay (ray : RayMatching.Ray) :
    (valleyRayLabel ray).switchWalls = true := by cases ray <;> rfl

/-- An E/W valley with one ray on the left, one in its middle, and a
suffix consisting entirely of rays. -/
def SingleRayValleyWithRaySuffix (w : List Junction) : Prop :=
  ∃ (left middle : RayMatching.Ray) (suffix : List RayMatching.Ray),
    w = [valleyRayLabel left, .east, valleyRayLabel middle, .west] ++ suffix.map valleyRayLabel

/-- The diagram search is complete on single-ray valleys with an
arbitrarily long ray suffix. -/
theorem solveWordCached_complete_of_single_ray_valley_suffix {w : List Junction}
    (shape : SingleRayValleyWithRaySuffix w)
    (folded : FlatFoldable (Assignment.fromJunctions false w.get)) : solveWordCached w = true := by
  obtain ⟨left, middle, suffix, rfl⟩ := shape
  by_cases same : middle = left
  · subst middle
    unfold valleyRayLabel
    simpa using solveWordCached_of_balanced_valley_match left [] [] suffix rfl
  · cases suffix with
    | nil => exact (solveWordCached_iff_flatFoldable_of_length_le_six _ (by simp)).mpr folded
    | cons ray suffix =>
      cases suffix with
      | nil => exact (solveWordCached_iff_flatFoldable_of_length_le_six _ (by simp)).mpr folded
      | cons next suffix =>
        have different : valleyRayLabel middle ≠ valleyRayLabel left := by
          cases middle <;> cases left <;> simp_all [valleyRayLabel]
        have factor : [valleyRayLabel left, .east, valleyRayLabel middle, .west,
            valleyRayLabel ray, valleyRayLabel next] <:+:
            [valleyRayLabel left, .east, valleyRayLabel middle, .west] ++
              (ray :: next :: suffix).map valleyRayLabel := by
          simpa using List.infix_append' ([] : List Junction)
            [valleyRayLabel left, .east, valleyRayLabel middle, .west, valleyRayLabel ray, valleyRayLabel next]
            (suffix.map valleyRayLabel)
        have blocked := ExtendedMismatchedValley.of_factor (valleyRayLabel_isRay left)
          (valleyRayLabel_isRay middle) different (Or.inl (valleyRayLabel_isRay ray))
          (valleyRayLabel_isRay next) factor
        exact (blocked.not_flatFoldable false folded).elim

/-- An E/W valley with a single middle ray and nonempty runs of
rays on both outer sides. -/
def SingleRayValley (w : List Junction) : Prop :=
  ∃ (left : List RayMatching.Ray) (middle : RayMatching.Ray) (right : List RayMatching.Ray),
    left ≠ [] ∧ right ≠ [] ∧
    w = left.map valleyRayLabel ++ [Junction.east, valleyRayLabel middle, .west] ++ right.map valleyRayLabel

private theorem reverseWord_ray_labels (labels : List RayMatching.Ray) :
    reverseWord (labels.map valleyRayLabel) = labels.reverse.map valleyRayLabel := by
  unfold reverseWord
  rw [← List.map_reverse, List.map_map]
  apply List.map_congr_left
  intro ray _
  cases ray <;> rfl

private theorem exists_two_final_rays (labels : List RayMatching.Ray) (long : 2 ≤ labels.length) :
    ∃ earlier before last, labels = earlier ++ [before, last] := by
  have size : labels.reverse.length = labels.length := by simp
  rcases read : labels.reverse with _ | ⟨last, _ | ⟨before, earlier⟩⟩
  · rw [read] at size
    simp at size
    omega
  · rw [read] at size
    simp at size
    omega
  · exact ⟨earlier.reverse, before, last, by
      rw [← List.reverse_reverse labels, read]
      simp [List.append_assoc]⟩

/-- Completeness for a two-turn valley with a single middle ray.
If both outer runs have at least two rays, the two outer extensions
obstruct a static fold. With a singleton outer run, terminal-ray
extension and reversal give the accepted cases. -/
theorem solveWordCached_complete_of_single_ray_valley {w : List Junction}
    (shape : SingleRayValley w) (folded : FlatFoldable (Assignment.fromJunctions false w.get)) :
    solveWordCached w = true := by
  obtain ⟨left, middle, right, ln, rn, rfl⟩ := shape
  cases left with
  | nil => contradiction
  | cons first left =>
    cases right with
    | nil => contradiction
    | cons next right =>
      by_cases singleton : left = []
      · subst left
        exact solveWordCached_complete_of_single_ray_valley_suffix
          ⟨first, middle, next :: right, rfl⟩ folded
      by_cases rightSingle : right = []
      · subst right
        let original := (first :: left).map valleyRayLabel ++ [Junction.east, valleyRayLabel middle, .west] ++
          [next].map valleyRayLabel
        have reversed : SingleRayValleyWithRaySuffix (reverseWord original) := by
          refine ⟨next, middle, (first :: left).reverse, ?_⟩
          unfold original
          rw [reverseWord_append, reverseWord_append, reverseWord_ray_labels, reverseWord_ray_labels]
          have turn : reverseWord [Junction.east, valleyRayLabel middle, .west] =
              [Junction.east, valleyRayLabel middle, .west] := by cases middle <;> rfl
          rw [turn]
          rfl
        have accepted := solveWordCached_complete_of_single_ray_valley_suffix reversed
          ((flatFoldable_iff_reverseWord false original).mp folded)
        exact (solveWordCached_reverseWord original) ▸ accepted
      · obtain ⟨earlier, before, last, read⟩ := exists_two_final_rays (first :: left) (by
          have := List.length_pos_iff.mpr singleton; simp; omega)
        obtain ⟨second, later, rfl⟩ := List.exists_cons_of_ne_nil rightSingle
        have factor : [valleyRayLabel before, valleyRayLabel last, .east, valleyRayLabel middle,
            .west, valleyRayLabel next, valleyRayLabel second] <:+:
            (first :: left).map valleyRayLabel ++ [Junction.east, valleyRayLabel middle, .west] ++
              (next :: second :: later).map valleyRayLabel := by
          rw [read, List.map_append]
          simpa [List.append_assoc] using List.infix_append' (earlier.map valleyRayLabel)
            [valleyRayLabel before, valleyRayLabel last, .east, valleyRayLabel middle,
              .west, valleyRayLabel next, valleyRayLabel second] (later.map valleyRayLabel)
        have blocked := reject_single_ray_valley_with_two_rays_on_each_end
          (valleyRayLabel_isRay before) (valleyRayLabel_isRay last) (valleyRayLabel_isRay middle)
          (valleyRayLabel_isRay next) (valleyRayLabel_isRay second) factor
        exact (blocked.2 false folded).elim

/-- A two-turn valley whose singleton outer ray matches a middle ray
after a balanced prefix, in either reading direction. -/
def BalancedValleyMatch (w : List Junction) : Prop :=
  ∃ (label : RayMatching.Ray) (lead middle suffix : List RayMatching.Ray),
    RayMatching.balance lead = 0 ∧
    let shape := [valleyRayLabel label, .east] ++ lead.map valleyRayLabel ++
      [valleyRayLabel label] ++ middle.map valleyRayLabel ++ [Junction.west] ++ suffix.map valleyRayLabel
    w = shape ∨ reverseWord w = shape

theorem BalancedValleyMatch.accepted {w : List Junction} (shape : BalancedValleyMatch w) :
    solveWordCached w = true := by
  obtain ⟨label, lead, middle, suffix, balanced, eq | eq⟩ := shape
  · rw [eq]
    exact solveWordCached_of_balanced_valley_match label lead middle suffix balanced
  · rw [← solveWordCached_reverseWord w, eq]
    exact solveWordCached_of_balanced_valley_match label lead middle suffix balanced

/-- A two-turn valley with one complete outer run aligned to the
middle run, with balanced gaps from their shared turn. -/
def ArrangedValley (w : List Junction) : Prop :=
  ∃ (left middle suffix : List RayMatching.Ray) (tailBalance : Int),
    left ≠ [] ∧ RayMatching.Arrangable 0 tailBalance left.reverse middle ∧
    let shape := left.map valleyRayLabel ++ [Junction.east] ++ middle.map valleyRayLabel ++
      [Junction.west] ++ suffix.map valleyRayLabel
    w = shape ∨ reverseWord w = shape

theorem ArrangedValley.accepted {w : List Junction} (shape : ArrangedValley w) :
    solveWordCached w = true := by
  obtain ⟨left, middle, suffix, _, nonempty, alignment, eq | eq⟩ := shape
  · rw [eq]
    exact solveWordCached_of_valley_arrangable suffix nonempty alignment
  · rw [← solveWordCached_reverseWord w, eq]
    exact solveWordCached_of_valley_arrangable suffix nonempty alignment

theorem ArrangedValley.folded {w : List Junction} (shape : ArrangedValley w) (first : Bool) :
    FlatFoldable (Assignment.fromJunctions first w.get) := by
  obtain ⟨left, middle, suffix, _, nonempty, alignment, eq | eq⟩ := shape
  · rw [eq]
    exact flatFoldable_of_valley_arrangable suffix nonempty alignment first
  · apply (flatFoldable_iff_reverseWord first w).mpr
    rw [eq]
    exact flatFoldable_of_valley_arrangable suffix nonempty alignment first

/-- Exactly two turns, east then west, with rays on both outer runs. -/
def TwoTurnValley (w : List Junction) : Prop :=
  ∃ left middle right : List RayMatching.Ray, left ≠ [] ∧ right ≠ [] ∧
    w = valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels right

theorem TwoTurnValley.sound {w : List Junction} (shape : TwoTurnValley w)
    (accepted : solveWordCached w = true) : FlatFoldable (Assignment.fromJunctions false w.get) := by
  obtain ⟨left, middle, right, hasLeft, hasRight, rfl⟩ := shape
  exact solveWordCached_sound_of_valley false left middle right hasLeft hasRight accepted

theorem TwoTurnValley.complete {w : List Junction} (shape : TwoTurnValley w)
    (folded : FlatFoldable (Assignment.fromJunctions false w.get)) : solveWordCached w = true := by
  obtain ⟨left, middle, right, hasLeft, hasRight, rfl⟩ := shape
  exact solveWordCached_complete_of_valley false left middle right hasLeft hasRight folded

/-- A ray-bounded two-turn factor that fails the matching test on both sides. -/
def UnarrangedTwoTurnValleyFactor (w : List Junction) : Prop :=
  ∃ left middle right : List RayMatching.Ray, left ≠ [] ∧ right ≠ [] ∧
    (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels right) <:+: w ∧
    (¬ ∃ v, RayMatching.Arrangable 0 v left.reverse middle) ∧
    (¬ ∃ v, RayMatching.Arrangable 0 v right middle.reverse)

theorem UnarrangedTwoTurnValleyFactor.not_flatFoldable {w : List Junction}
    (shape : UnarrangedTwoTurnValleyFactor w) (first : Bool) :
    ¬ FlatFoldable (Assignment.fromJunctions first w.get) := by
  obtain ⟨left, middle, right, hasLeft, hasRight, factor, noLeft, noRight⟩ := shape
  exact not_flatFoldable_of_unarranged_valley_factor first left middle right hasLeft hasRight factor noLeft noRight

theorem UnarrangedTwoTurnValleyFactor.solveWordCached_eq_false {w : List Junction}
    (shape : UnarrangedTwoTurnValleyFactor w) : solveWordCached w = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨left, middle, right, hasLeft, hasRight, factor, noLeft, noRight⟩ := shape
  exact (arranged_valley_factor_of_solveWordCached accepted hasLeft hasRight factor).elim noLeft noRight

/-- A valley with exactly one ray on each outer run. -/
def SingletonOuterValley (w : List Junction) : Prop :=
  ∃ (left right : RayMatching.Ray) (middle : List RayMatching.Ray),
    w = [valleyRayLabel left, .east] ++ middle.map valleyRayLabel ++ [Junction.west, valleyRayLabel right]

theorem SingletonOuterValley.complete {w : List Junction} (shape : SingletonOuterValley w)
    (folded : FlatFoldable (Assignment.fromJunctions false w.get)) :
    solveWordCached w = true := by
  obtain ⟨left, right, middle, rfl⟩ := shape
  exact solveWordCached_complete_of_singleton_outer_valley false left middle right folded

/-- A two-turn factor with singleton outer runs that fails both anchored matches. -/
def UnarrangedSingletonValleyFactor (w : List Junction) : Prop :=
  ∃ (left right : RayMatching.Ray) (middle : List RayMatching.Ray),
    ([valleyRayLabel left, .east] ++ middle.map valleyRayLabel ++ [Junction.west, valleyRayLabel right]) <:+: w ∧
    (¬ ∃ v, RayMatching.Arrangable 0 v [left] middle) ∧
    (¬ ∃ v, RayMatching.Arrangable 0 v [right] middle.reverse)

theorem UnarrangedSingletonValleyFactor.not_flatFoldable {w : List Junction}
    (shape : UnarrangedSingletonValleyFactor w) (first : Bool) :
    ¬ FlatFoldable (Assignment.fromJunctions first w.get) := by
  obtain ⟨left, right, middle, factor, noLeft, noRight⟩ := shape
  exact not_flatFoldable_of_unarranged_singleton_valley_factor first left middle right factor noLeft noRight

/-- A two-turn valley with exactly two rays between its turns. -/
def TwoMiddleRayValley (w : List Junction) : Prop :=
  ∃ (left right : List RayMatching.Ray) (a b : RayMatching.Ray), left ≠ [] ∧ right ≠ [] ∧
    w = valleyLabels left ++ [Junction.east] ++ valleyLabels [a,b] ++ [Junction.west] ++ valleyLabels right

theorem TwoMiddleRayValley.complete {w : List Junction} (shape : TwoMiddleRayValley w)
    (folded : FlatFoldable (Assignment.fromJunctions false w.get)) : solveWordCached w = true := by
  obtain ⟨left, right, a, b, nonemptyL, nonemptyR, rfl⟩ := shape
  exact solveWordCached_complete_of_two_middle_rays false left right a b nonemptyL nonemptyR folded

/-- A valley factor with two middle rays that fails both anchored matches. -/
def UnarrangedTwoMiddleValleyFactor (w : List Junction) : Prop :=
  ∃ (left right : List RayMatching.Ray) (a b : RayMatching.Ray), left ≠ [] ∧ right ≠ [] ∧
    (valleyLabels left ++ [Junction.east] ++ valleyLabels [a,b] ++ [Junction.west] ++ valleyLabels right) <:+: w ∧
    (¬ ∃ v, RayMatching.Arrangable 0 v left.reverse [a,b]) ∧
    (¬ ∃ v, RayMatching.Arrangable 0 v right [b,a])

theorem UnarrangedTwoMiddleValleyFactor.not_flatFoldable {w : List Junction}
    (shape : UnarrangedTwoMiddleValleyFactor w) (first : Bool) :
    ¬ FlatFoldable (Assignment.fromJunctions first w.get) := by
  obtain ⟨left, right, a, b, nonemptyL, nonemptyR, factor, noLeft, noRight⟩ := shape
  exact not_flatFoldable_of_unarranged_two_middle_valley_factor first left right a b
    nonemptyL nonemptyR factor noLeft noRight

/-- A checked prefix with a highest final run can continue through
west turns followed by east turns, in either traversal direction. -/
def HighestFinishContinuation (w : List Junction) : Prop :=
  ∃ (pre : List RayDiagram.Run) (last : RayDiagram.Run) (suffix : List Junction),
    RayDiagram.check (pre ++ [last]) = true ∧ (∀ s ∈ pre, s.height < last.height) ∧
    (¬ [Junction.east, Junction.west] <+ suffix) ∧
    let reads := RayDiagram.word (pre ++ [last]) ++ suffix
    w = reads ∨ reverseWord w = reads

/-- Two checked factors with highest final runs can enclose a middle
word whose west turns precede its east turns. The right factor is
read in reverse. -/
def HighestFinishSplice (w : List Junction) : Prop :=
  ∃ (pre post : List RayDiagram.Run) (left right : RayDiagram.Run) (middle : List Junction),
    RayDiagram.check (pre ++ [left]) = true ∧ RayDiagram.check (post ++ [right]) = true ∧
    (∀ s ∈ pre, s.height < left.height) ∧ (∀ s ∈ post, s.height < right.height) ∧
    (¬ [Junction.east, Junction.west] <+ middle) ∧
    let reads := RayDiagram.word (pre ++ [left]) ++ middle ++ reverseWord (RayDiagram.word (post ++ [right]))
    w = reads ∨ reverseWord w = reads

theorem HighestFinishSplice.accepted {w : List Junction} (shape : HighestFinishSplice w) :
    solveWordCached w = true := by
  obtain ⟨pre,post,left,right,middle,checkLeft,checkRight,highLeft,highRight,noValley,read⟩ := shape
  obtain ⟨runs,valid,reads⟩ :=
    RayDiagram.exists_check_splice_over_peak checkLeft checkRight highLeft highRight noValley
  have accepted := (AcceptedGap.solveWordCached_iff_diagram _).mpr ⟨runs,reads,valid⟩
  rcases read with eq | eq
  · exact eq.symm ▸ accepted
  · exact (solveWordCached_reverseWord w).symm ▸ (eq.symm ▸ accepted)

/-- Two enclosing end tunnels join factors whose exposed static walls
give clear endpoints, provided the intervening turns go up before down. -/
theorem HighestFinishSplice.of_enclosing_turns {u middle v : List Junction} {first : Bool}
    (clearLeft : (∃ layout : TunnelWallOrder first u.get, layout.TerminalPageExposed) →
      ∃ (pre : List RayDiagram.Run) (last : RayDiagram.Run), RayDiagram.check (pre ++ [last]) = true ∧ RayDiagram.word (pre ++ [last]) = u ∧
        ∀ s ∈ pre, last.height < s.height → s.covers last.finish = false)
    (clearRight : ∀ phase, (∃ layout : TunnelWallOrder phase v.get, layout.TerminalPageExposed) →
      ∃ (pre : List RayDiagram.Run) (last : RayDiagram.Run), RayDiagram.check (pre ++ [last]) = true ∧ RayDiagram.word (pre ++ [last]) = v ∧
        ∀ s ∈ pre, last.height < s.height → s.covers last.finish = false)
    (noValley : ¬ [Junction.east, Junction.west] <+ middle) :
    let w := u ++ Junction.west :: (middle ++ Junction.east :: reverseWord v)
    ∀ layout : TunnelWallOrder first w.get,
      (∀ q : Fin (w.length + 1), q.val ≤ u.length →
        InsideTunnel (wallInterval layout.wallRank q)
          (wallInterval layout.wallRank ⟨u.length + 1, by simp [w]⟩)) →
      (∀ q : Fin (w.length + 1), u.length + middle.length + 2 ≤ q.val →
        InsideTunnel (wallInterval layout.wallRank q)
          (wallInterval layout.wallRank ⟨u.length + middle.length + 1, by simp [w]⟩)) →
      HighestFinishSplice w := by
  intro w layout leftEncloses rightEncloses
  obtain ⟨left, phase, right⟩ := layout.exists_exposed_prefixes_of_enclosing_turns leftEncloses rightEncloses
  obtain ⟨pre,a,validA,readA,highA⟩ :=
    (RayDiagram.exists_check_highest_finish_west_iff u).mpr (clearLeft left)
  obtain ⟨post,b,validB,readB,highB⟩ :=
    (RayDiagram.exists_check_highest_finish_west_iff v).mpr (clearRight phase right)
  refine ⟨pre,post,a,b,middle,validA,validB,highA,highB,noValley,Or.inl ?_⟩
  rw [readA, readB, reverseWord_append]
  have revWest : reverseWord [Junction.west] = [Junction.east] := rfl
  rw [revWest]
  simp only [w, List.append_assoc, List.cons_append, List.nil_append]

/-- Two single east descents read towards enclosing turns supply
a splice certificate across the intervening peak word. -/
theorem HighestFinishSplice.of_enclosing_turns_between_descents (first : Bool)
    (outerLeft floorLeft outerRight floorRight : List RayMatching.Ray)
    (hasLeft : outerLeft ≠ []) (hasRight : outerRight ≠ [])
    (middle : List Junction) (noValley : ¬ [Junction.east, Junction.west] <+ middle) :
    let u := valleyLabels outerLeft ++ [Junction.east] ++ valleyLabels floorLeft
    let v := valleyLabels outerRight ++ [Junction.east] ++ valleyLabels floorRight
    let w := u ++ Junction.west :: (middle ++ Junction.east :: reverseWord v)
    ∀ layout : TunnelWallOrder first w.get,
      (∀ q : Fin (w.length + 1), q.val ≤ u.length →
        InsideTunnel (wallInterval layout.wallRank q)
          (wallInterval layout.wallRank ⟨u.length + 1, by simp [w]⟩)) →
      (∀ q : Fin (w.length + 1), u.length + middle.length + 2 ≤ q.val →
        InsideTunnel (wallInterval layout.wallRank q)
          (wallInterval layout.wallRank ⟨u.length + middle.length + 1, by simp [w]⟩)) →
      HighestFinishSplice w := by
  intro u v w layout leftEncloses rightEncloses
  exact HighestFinishSplice.of_enclosing_turns
    (one_east_terminal_exposure_iff_clear_finish first outerLeft floorLeft hasLeft).mp
    (fun phase => (one_east_terminal_exposure_iff_clear_finish phase outerRight floorRight hasRight).mp)
    noValley layout leftEncloses rightEncloses

/-- An enclosing peak joins two factors whose exposed static walls
give clear endpoints in checked drawings. -/
theorem HighestFinishSplice.of_enclosing_peak {u v : List Junction} {first : Bool}
    (clearLeft : (∃ layout : TunnelWallOrder first u.get, layout.TerminalPageExposed) →
      ∃ (pre : List RayDiagram.Run) (last : RayDiagram.Run), RayDiagram.check (pre ++ [last]) = true ∧ RayDiagram.word (pre ++ [last]) = u ∧
        ∀ s ∈ pre, last.height < s.height → s.covers last.finish = false)
    (clearRight : ∀ phase, (∃ layout : TunnelWallOrder phase v.get, layout.TerminalPageExposed) →
      ∃ (pre : List RayDiagram.Run) (last : RayDiagram.Run), RayDiagram.check (pre ++ [last]) = true ∧ RayDiagram.word (pre ++ [last]) = v ∧
        ∀ s ∈ pre, last.height < s.height → s.covers last.finish = false)
    (layout : TunnelWallOrder first (u ++ Junction.west :: .east :: reverseWord v).get)
    (encloses : ∀ q ≠ (⟨u.length + 1, by simp⟩ : Fin ((u ++ Junction.west :: .east :: reverseWord v).length + 1)),
      InsideTunnel (wallInterval layout.wallRank q)
        (wallInterval layout.wallRank ⟨u.length + 1, by simp⟩)) :
    HighestFinishSplice (u ++ Junction.west :: .east :: reverseWord v) := by
  apply HighestFinishSplice.of_enclosing_turns (middle := []) clearLeft clearRight (by decide) layout
  · intro q bound
    apply encloses q
    intro eq
    have same : q.val = u.length + 1 := congrArg Fin.val eq
    omega
  · intro q bound
    have different : q ≠ (⟨u.length + 1, by simp⟩ : Fin ((u ++ Junction.west :: .east :: reverseWord v).length + 1)) := by
      intro eq
      have same : q.val = u.length + 1 := congrArg Fin.val eq
      simp only [List.length_nil, Nat.add_zero] at bound
      omega
    simpa only [List.length_nil, Nat.add_zero] using encloses q different

/-- Two single east descents read towards an enclosing peak supply
the splice certificate, including when neither factor finishes highest. -/
theorem HighestFinishSplice.of_enclosing_peak_between_descents (first : Bool)
    (outerLeft floorLeft outerRight floorRight : List RayMatching.Ray)
    (hasLeft : outerLeft ≠ []) (hasRight : outerRight ≠ []) :
    let u := valleyLabels outerLeft ++ [Junction.east] ++ valleyLabels floorLeft
    let v := valleyLabels outerRight ++ [Junction.east] ++ valleyLabels floorRight
    let w := u ++ Junction.west :: .east :: reverseWord v
    ∀ layout : TunnelWallOrder first w.get,
      (∀ q ≠ (⟨u.length + 1, by simp [w]⟩ : Fin (w.length + 1)),
        InsideTunnel (wallInterval layout.wallRank q)
          (wallInterval layout.wallRank ⟨u.length + 1, by simp [w]⟩)) →
      HighestFinishSplice w := by
  intro u v w layout encloses
  exact HighestFinishSplice.of_enclosing_peak
    (one_east_terminal_exposure_iff_clear_finish first outerLeft floorLeft hasLeft).mp
    (fun phase => (one_east_terminal_exposure_iff_clear_finish phase outerRight floorRight hasRight).mp)
    layout encloses

/-- A static stack with an enclosing west-to-east peak between two
ray-bounded valleys supplies a splice certificate for completeness. -/
theorem HighestFinishSplice.of_enclosing_valleys (first : Bool)
    (outerLeft floorLeft innerLeft outerRight floorRight innerRight : List RayMatching.Ray)
    (hasLeft : outerLeft ≠ []) (hasRight : outerRight ≠ []) :
    let u := valleyLabels outerLeft ++ [Junction.east] ++ valleyLabels floorLeft ++ [Junction.west] ++ valleyLabels innerLeft
    let v := valleyLabels outerRight ++ [Junction.east] ++ valleyLabels floorRight ++ [Junction.west] ++ valleyLabels innerRight
    let w := u ++ Junction.west :: .east :: reverseWord v
    ∀ layout : TunnelWallOrder first w.get,
      (∀ q ≠ (⟨u.length + 1, by simp [w]⟩ : Fin (w.length + 1)),
        InsideTunnel (wallInterval layout.wallRank q)
          (wallInterval layout.wallRank ⟨u.length + 1, by simp [w]⟩)) →
      HighestFinishSplice w := by
  intro u v w layout encloses
  obtain ⟨⟨pre,left,checkLeft,readLeft,highLeft⟩,⟨post,right,checkRight,readRight,highRight⟩⟩ :=
    highest_finishes_of_enclosing_valleys first outerLeft floorLeft innerLeft outerRight floorRight innerRight
      hasLeft hasRight layout encloses
  refine ⟨pre,post,left,right,[Junction.west,Junction.east],checkLeft,checkRight,highLeft,highRight,by decide,Or.inl ?_⟩
  rw [readLeft, readRight]
  simp only [w,u,v,List.append_assoc,List.cons_append,List.nil_append]

theorem HighestFinishContinuation.splice {w : List Junction} (shape : HighestFinishContinuation w) :
    HighestFinishSplice w := by
  obtain ⟨pre,left,middle,valid,highest,noValley,read⟩ := shape
  obtain ⟨post,right,empty,checkRight,highRight⟩ :=
    RayDiagram.exists_of_no_east_with_highest_finish [] (by simp)
  exact ⟨pre,post,left,right,middle,valid,checkRight,highest,highRight,noValley,by
    simpa only [empty,reverseWord,List.reverse_nil,List.map_nil,List.append_nil] using read⟩

theorem HighestFinishContinuation.accepted {w : List Junction} (shape : HighestFinishContinuation w) :
    solveWordCached w = true :=
  shape.splice.accepted

/-- A checked factor can finish with a west turn and a ray and still
require an earlier run above its final run. -/
theorem nesws_has_no_highest_finish :
    solveWordCached [.north, .east, .south, .west, .south] = true ∧
      ¬ ∃ (pre : List RayDiagram.Run) (last : RayDiagram.Run), RayDiagram.word (pre ++ [last]) = [.north, .east, .south, .west, .south] ∧
        RayDiagram.check (pre ++ [last]) = true ∧ ∀ s ∈ pre, s.height < last.height := by
  refine ⟨(AcceptedGap.solveWordCached_iff_diagram _).mpr ⟨
    [⟨0, 5, 2, [(1, .north)]⟩, ⟨5, 2, 0, [(3, .south)]⟩, ⟨2, 4, 1, [(3, .south)]⟩],
    by decide, by decide⟩, ?_⟩
  rintro ⟨pre,last,read,valid,highest⟩
  have extended := solveWordCached_append_rays_of_highest_finish valid highest [.south]
  have empty : solveWordCached [.north, .east, .south, .west, .south, .south] = false :=
    (ExtendedMismatchedValley.of_factor (left := .north) (middle := .south)
      (next := .south) (right := .south) rfl rfl (by decide) (Or.inl rfl) rfl
      (List.infix_refl _)).solveWordCached_eq_false
  have yes : solveWordCached [.north, .east, .south, .west, .south, .south] = true := by
    simpa [read] using extended
  exact Bool.false_ne_true (empty.symm.trans yes)

/-- The remaining completeness case after contracting equal turn pairs
and sufficiently long alternating ray runs, with the explicit
valley cases removed. The induction hypothesis gives acceptance for every
shorter flat-foldable word. -/
def RemainingNorthCompletenessWith (conclusion : List Junction → Prop) : Prop :=
    (∀ w : List Junction, 7 < w.length → ¬ KnownValleyObstruction w → ¬ RayBoundedTurnChains w →
      2 < (w.filter (fun j => !j.switchWalls)).length →
      ¬ ArrangedValleyContinuation w → ¬ ArrangedValleySplice w → ¬ AlternatingThreeTurnValley w → ¬ ArrangedRightValleyPrefix w → ¬ ArrangedNestedValleyPrefix w →
      ¬ AcceptedPairExpansion w → ¬ UnarrangedTwoTurnValleyFactor w → ¬ RejectedAlternatingThreeTurnFactor w →
      ¬ ValleyRayCountObstruction w → ¬ ValleyAdjustedMatchObstruction w →
      TurnContraction.NoEqualTurnPair w → ¬ HasContractibleAlternatingRayRun w → ¬ [Junction.east, Junction.west] <:+: w →
      ¬ HighestFinishSplice w →
      (∀ u : List Junction, u.length < w.length →
        FlatFoldable (Assignment.fromJunctions false u.get) → solveWordCached u = true) →
      w.head? = some .north →
      w.getLast?.any Junction.switchWalls = true → [Junction.east, Junction.west] <+ w →
      conclusion w)

/-- The residual north cases with the usual static-to-cached conclusion. -/
def RemainingNorthCompleteness : Prop :=
  RemainingNorthCompletenessWith (fun w => FlatFoldable (Assignment.fromJunctions false w.get) →
    solveWordCached w = true)

theorem solveAssignment_complete_iff_no_long_alternating_runs :
    (∀ {n : Nat} (mv : Assignment (n + 1)), FlatFoldable mv → solveAssignment mv = true) ↔
    RemainingNorthCompleteness := by
  rw [solveAssignment_complete_iff_north_endpoint_with_east_before_west]
  constructor
  · intro complete w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact complete w
  · intro complete w
    induction w using (measure (fun w : List Junction => w.length)).wf.induction with
    | h w ih =>
      intro firstNorth lastRay eastBeforeWest folded
      by_cases continuation : HighestFinishSplice w
      · exact continuation.accepted
      by_cases few : (w.filter (fun j => !j.switchWalls)).length ≤ 2
      · exact (solveWordCached_iff_flatFoldable_of_at_most_two_turns false w few).mpr folded
      by_cases threeTurn : AlternatingThreeTurnValley w
      · exact (threeTurn.solver_correct false).mpr folded
      by_cases rightPrefix : ArrangedRightValleyPrefix w
      · exact (rightPrefix.accepted_and_folded false).1
      by_cases nestedPrefix : ArrangedNestedValleyPrefix w
      · exact (nestedPrefix.accepted_and_folded false).1
      by_cases splice : ArrangedValleySplice w
      · exact (splice.accepted_and_folded false).1
      by_cases expanded : AcceptedPairExpansion w
      · exact (expanded.accepted_and_folded false).1
      by_cases reduced : TurnContraction.NoEqualTurnPair w
      · by_cases length : w.length ≤ 7
        · exact (solveWordCached_iff_flatFoldable_of_length_le_seven w length).mpr folded
        · by_cases descent : RayBoundedTurnChains w
          · exact (descent.solver_correct false).mpr folded
          · by_cases matching : ArrangedValleyContinuation w
            · exact (matching.accepted_and_folded false).1
            · by_cases alternating : HasContractibleAlternatingRayRun w
              · obtain ⟨short, smaller, head, last, contracted, lift⟩ := alternating.exists_shorter lastRay folded
                apply lift
                by_cases valley : [Junction.east, Junction.west] <+ short
                · exact ih short smaller (head.trans firstNorth) last valley contracted
                · exact solveWordCached_of_no_east_before_west valley
              · have separated := RayBoundedAlternatingValleys.not_infix_east_west
                  (fun bad => bad.not_flatFoldable false folded) reduced (List.infix_refl w)
                  (by simp [firstNorth,Junction.switchWalls]) lastRay
                have allShorter (u : List Junction) (len : u.length < w.length)
                    (valid : FlatFoldable (Assignment.fromJunctions false u.get)) :
                    solveWordCached u = true :=
                  solveWordCached_complete_of_north_cases_at_most u (fun v bound => ih v (bound.trans_lt len)) valid
                exact complete w (Nat.lt_of_not_ge length)
                  (fun obstruction => obstruction.not_flatFoldable false folded) descent (Nat.lt_of_not_ge few) matching splice threeTurn rightPrefix nestedPrefix expanded
                  (fun bad => bad.not_flatFoldable false folded) (fun bad => bad.not_flatFoldable false folded)
                  (fun bad => bad.not_flatFoldable false folded) (fun bad => bad.not_flatFoldable false folded)
                  reduced alternating separated continuation allShorter
                  firstNorth lastRay eastBeforeWest folded
      · obtain ⟨leading, trailing, east, rfl⟩ := not_not.mp reduced
        let turn : Junction := if east then .east else .west
        let short := leading ++ trailing
        have contracted : FlatFoldable (Assignment.fromJunctions false short.get) :=
          TurnContraction.flatFoldable_contract_turn_pair false leading trailing east folded
        have shortAccepted : solveWordCached short = true := by
          by_cases valley : [Junction.east, Junction.west] <+ short
          · have shorter : short.length < (leading ++ turn :: turn :: trailing).length := by simp [short]
            have head : short.head? = some .north := by
              cases leading with
              | nil => cases east <;> simp at firstNorth
              | cons a rest => simpa [short] using firstNorth
            have last : short.getLast?.any Junction.switchWalls = true := by
              cases trailing with
              | nil => cases east <;> simp [List.getLast?_append, Junction.switchWalls] at lastRay
              | cons a rest => simpa [short, List.getLast?_append] using lastRay
            exact ih short shorter head last valley contracted
          · exact solveWordCached_of_no_east_before_west valley
        exact solveWordCached_insert_turn_pair leading trailing east shortAccepted

/-- Completeness reduces to long reduced words with a north opening,
a ray at the other endpoint, and an east turn before a west turn. -/
theorem solveAssignment_complete_iff_remaining_north_cases :
    (∀ {n : Nat} (mv : Assignment (n + 1)), FlatFoldable mv → solveAssignment mv = true) ↔
    (∀ w : List Junction, 7 < w.length → ¬ KnownValleyObstruction w → ¬ RayBoundedTurnChains w →
      TurnContraction.IsReduced w → w.head? = some .north →
      w.getLast?.any Junction.switchWalls = true → [Junction.east, Junction.west] <+ w →
      FlatFoldable (Assignment.fromJunctions false w.get) → solveWordCached w = true) := by
  constructor
  · intro complete w _ _ _ _
    exact (solveAssignment_complete_iff_north_endpoint_with_east_before_west.mp complete) w
  · intro complete
    apply solveAssignment_complete_iff_no_long_alternating_runs.mpr
    intro w length unobstructed notDescent _ _ _ _ _ _ _ _ _ _ _ reduced _ _ _ _
    exact complete w length unobstructed notDescent reduced.isReduced

/-- Soundness for a checked word whose unresolved component still
contains an internal ray. -/
def RemainingComponentSoundnessAt (w : List Junction) : Prop :=
    7 < w.length → TurnContraction.NoEqualTurnPair w → ¬ KnownValleyObstruction w →
      ¬ TwoTurnValley w → ¬ AlternatingThreeTurnValley w → ¬ ArrangedRightValleyPrefix w → ¬ ArrangedNestedValleyPrefix w →
      ¬ UnarrangedTwoTurnValleyFactor w → ¬ PrunableTerminalTurn w →
      (∀ leading core trailing : List Junction, w = leading ++ (core ++ trailing) →
        (∀ j ∈ leading, j = .east ∨ j = .west) → (∀ j ∈ trailing, j = .east ∨ j = .west) →
        6 < core.length ∧ [Junction.east, Junction.west] <+ core ∧ ¬ RayBoundedTurnChains core ∧
          ¬ AcceptedPairExpansion core ∧ ¬ ArrangedValleyContinuation core ∧ ¬ ArrangedValleySplice core ∧
          ¬ ArrangedRightValleyPrefix core ∧ 2 < (core.filter (fun j => !j.switchWalls)).length ∧
          (core.head?.any Junction.switchWalls = true → core.getLast?.any Junction.switchWalls = true →
            ¬ [Junction.east, Junction.west] <:+: core)) →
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
            ¬ Nonempty (blocks.SpanningCoveredCeiling i order injective stations checked) ∧
            ¬ Nonempty (blocks.AlignedCoveredCeiling i order injective stations checked)) →
          FlatFoldable (Assignment.fromJunctions false w.get)

def RemainingComponentSoundness : Prop := ∀ w, RemainingComponentSoundnessAt w

/-- Soundness reduces to the unresolved components of words without a
sufficiently long alternating run. -/
theorem solveAssignment_sound_iff_no_long_alternating_runs :
    (∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true → FlatFoldable mv) ↔
    (∀ w, ¬ HasLongAlternatingRayRun w → RemainingComponentSoundnessAt w) := by
  constructor
  · intro sound w _ _ _ _ _ _ _ _ _ _ _ x height order injective stations checked _ _ _
    exact (solveAssignment_sound_iff_word.mp sound) w
      ((AcceptedGap.solveWordCached_iff_indexed_diagram w).mpr
        ⟨x, height, order, injective, stations, checked⟩)
  · intro sound
    apply solveAssignment_sound_iff_word.mpr
    intro w
    induction w using (measure (fun w : List Junction => w.length)).wf.induction with
    | h w ih =>
      intro accepted
      by_cases small : w.length ≤ 7
      · exact (solveWordCached_iff_flatFoldable_of_length_le_seven w small).mp accepted
      by_cases threeTurn : AlternatingThreeTurnValley w
      · exact (threeTurn.solver_correct false).mp accepted
      by_cases rightPrefix : ArrangedRightValleyPrefix w
      · exact (rightPrefix.accepted_and_folded false).2
      by_cases nestedPrefix : ArrangedNestedValleyPrefix w
      · exact (nestedPrefix.accepted_and_folded false).2
      by_cases unreduced : ¬ TurnContraction.NoEqualTurnPair w
      · obtain ⟨leading,trailing,east,rfl⟩ := not_not.mp unreduced
        have smaller : (leading ++ trailing).length <
            (leading ++ (if east then Junction.east else .west) ::
              (if east then Junction.east else .west) :: trailing).length := by simp
        exact (TurnContraction.flatFoldable_turn_pair_iff false leading trailing east).mpr
          (ih _ smaller ((solveWordCached_turn_pair_iff leading trailing east).mp accepted))
      by_cases prunable : PrunableTerminalTurn w
      · obtain ⟨short, smaller, solver, stack⟩ := prunable.exists_shorter false
        exact stack (ih short smaller solver)
      by_cases twoTurnWord : TwoTurnValley w
      · exact twoTurnWord.sound accepted
      by_cases alternating : HasLongAlternatingRayRun w
      · obtain ⟨short, smaller, solver, stack⟩ := alternating.exists_shorter_equivalent false
        exact stack.mpr (ih short smaller (solver.mp accepted))
      · apply flatFoldable_of_opposite_interface_component_soundness w accepted
        intro x height order injective stations checked blocks top unresolved
        by_cases simple : ∃ leading core trailing : List Junction, w = leading ++ (core ++ trailing) ∧
            (∀ j ∈ leading, j = .east ∨ j = .west) ∧ (∀ j ∈ trailing, j = .east ∨ j = .west) ∧
            (core.length ≤ 6 ∨ (¬ [Junction.east, Junction.west] <+ core) ∨ RayBoundedTurnChains core ∨
              AcceptedPairExpansion core ∨ ArrangedValleyContinuation core ∨ ArrangedValleySplice core ∨
              ArrangedRightValleyPrefix core ∨ (core.filter (fun j => !j.switchWalls)).length ≤ 2)
        · obtain ⟨leading, core, trailing, rfl, leftTurns, rightTurns, length | peak | descent | expanded | arranged | spliced | rightMatch | few⟩ := simple
          · exact (solveWordCached_iff_flatFoldable_of_core_length_le_six
              leading core trailing length leftTurns rightTurns).mp accepted
          · exact (solveWordCached_iff_flatFoldable_of_peak_core
              false leading core trailing leftTurns rightTurns peak).mp accepted
          · exact (solveWordCached_iff_flatFoldable_of_turn_chains_core
              false leading core trailing leftTurns rightTurns descent).mp accepted
          · rw [flatFoldable_iff_prepend_terminal_turns false leading (core ++ trailing) leftTurns,
              flatFoldable_iff_append_terminal_turns false core trailing rightTurns]
            exact (expanded.accepted_and_folded false).2
          · rw [flatFoldable_iff_prepend_terminal_turns false leading (core ++ trailing) leftTurns,
              flatFoldable_iff_append_terminal_turns false core trailing rightTurns]
            exact (arranged.accepted_and_folded false).2
          · rw [flatFoldable_iff_prepend_terminal_turns false leading (core ++ trailing) leftTurns,
              flatFoldable_iff_append_terminal_turns false core trailing rightTurns]
            exact (spliced.accepted_and_folded false).2
          · rw [flatFoldable_iff_prepend_terminal_turns false leading (core ++ trailing) leftTurns,
              flatFoldable_iff_append_terminal_turns false core trailing rightTurns]
            exact (rightMatch.accepted_and_folded false).2
          · exact (solveWordCached_iff_flatFoldable_of_at_most_two_core_turns false leading core trailing
              few leftTurns rightTurns).mp accepted
        · obtain ⟨i, large, pairs, missing⟩ := unresolved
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
          have lacksAlignedAssembly :
              ¬ Nonempty (blocks.AlignedCoveredCeiling i order injective stations checked) :=
            fun ⟨cert⟩ => missing (cert.withOppositeInterfaces blocks order injective stations checked)
          apply sound w alternating (Nat.lt_of_not_ge small) (not_not.mp unreduced) ?_ twoTurnWord threeTurn rightPrefix nestedPrefix ?_ prunable ?_ x height order injective stations checked blocks top
            ⟨i, five, pairs, missing, obstruction, multipleLowerRuns, lacksTwoRunAssembly,
              lacksUncoveredChainAssembly, lacksCutFreeAssembly, lacksSpanningAssembly, lacksAlignedAssembly⟩
          · intro bad
            exact Bool.noConfusion (accepted.symm.trans bad.solveWordCached_eq_false)
          · intro bad
            exact Bool.noConfusion (accepted.symm.trans bad.solveWordCached_eq_false)
          · intro leading core trailing reads leftTurns rightTurns
            have long := fun small => simple ⟨leading, core, trailing, reads, leftTurns, rightTurns, Or.inl small⟩
            have valley := fun missing => simple
              ⟨leading, core, trailing, reads, leftTurns, rightTurns, Or.inr (Or.inl missing)⟩
            have descent := fun occurs => simple
              ⟨leading, core, trailing, reads, leftTurns, rightTurns, Or.inr (Or.inr (Or.inl occurs))⟩
            have expansion := fun expanded => simple
              ⟨leading, core, trailing, reads, leftTurns, rightTurns, Or.inr (Or.inr (Or.inr (Or.inl expanded)))⟩
            have arranged := fun shape => simple
              ⟨leading, core, trailing, reads, leftTurns, rightTurns,
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inl shape))))⟩
            have spliced := fun shape => simple
              ⟨leading, core, trailing, reads, leftTurns, rightTurns,
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl shape)))))⟩
            have rightMatch := fun shape => simple
              ⟨leading, core, trailing, reads, leftTurns, rightTurns,
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl shape))))))⟩
            have few := fun bound => simple
              ⟨leading, core, trailing, reads, leftTurns, rightTurns,
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr bound))))))⟩
            refine ⟨Nat.lt_of_not_ge long, not_not.mp valley, descent, expansion,
              arranged, spliced, rightMatch, Nat.lt_of_not_ge few,?_⟩
            exact RayBoundedAlternatingValleys.not_infix_east_west
              (fun bad => Bool.noConfusion (accepted.symm.trans bad.solveWordCached_eq_false))
              (not_not.mp unreduced) (reads.symm ▸ List.infix_append' leading core trailing)

/-- Full correctness reduces to two cases on reduced words. Soundness
requires a large unresolved component with an internal ray.
Completeness requires a long unobstructed word with ray endpoints.
Both cases require an east turn before a west turn. -/
theorem solveAssignment_correct_iff_remaining_cases :
    (∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true ↔ FlatFoldable mv) ↔
    RemainingComponentSoundness ∧
    (∀ w : List Junction, 7 < w.length → ¬ KnownValleyObstruction w → ¬ RayBoundedTurnChains w →
      TurnContraction.IsReduced w → w.head?.any Junction.switchWalls = true →
      w.getLast?.any Junction.switchWalls = true →
      [Junction.east, Junction.west] <+ w → FlatFoldable (Assignment.fromJunctions false w.get) →
      solveWordCached w = true) := by
  constructor
  · intro correct
    refine ⟨?_, ?_⟩
    · intro w _ _ _ _ _ _ _ _ _ _ x height order injective stations checked _ _ _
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
    · intro w _ reduced _ _ _ _ _ _ _ _ x height order injective stations checked _ _ _
      have accepted := (AcceptedGap.solveWordCached_iff_indexed_diagram w).mpr
        ⟨x, height, order, injective, stations, checked⟩
      exact (reducedCorrect w reduced.isReduced).mp accepted
    · intro w _ _ _ reduced _ _ _ folded
      exact (reducedCorrect w reduced).mpr folded

private theorem longest_reverse_suffix_after_west (fits : List Junction → Prop)
    (empty : fits [])
    (extend : ∀ (u : List Junction) (j : Junction), j ≠ Junction.east → fits u → fits (u ++ [j])) (w : List Junction) :
    fits (reverseWord w) ∨
      ∃ u v : List Junction, w = u ++ Junction.west :: v ∧ fits (reverseWord v) ∧
        ∀ i ≤ u.length, ¬ fits (reverseWord (w.drop i)) := by
  classical
  have someSuffix : ∃ i, fits (reverseWord (w.drop i)) :=
    ⟨w.length, by simpa [List.drop_length,reverseWord] using empty⟩
  let first := Nat.find someSuffix
  have selected : fits (reverseWord (w.drop first)) := Nat.find_spec someSuffix
  have bound : first ≤ w.length := Nat.find_min' someSuffix (by simpa [List.drop_length,reverseWord] using empty)
  have earlier : ∀ i < first, ¬ fits (reverseWord (w.drop i)) :=
    fun i lt next => lt.not_ge (Nat.find_min' someSuffix next)
  cases eq : first with
  | zero =>
    exact Or.inl (by simpa [eq] using selected)
  | succ i =>
    have index : i < w.length := by omega
    let j := w[i]
    let u := w.take i
    let v := w.drop (i+1)
    have tail : w.drop i = j :: v := List.drop_eq_getElem_cons index
    have backwards : reverseWord (w.drop i) = reverseWord v ++ [j.reverseTurn] := by
      rw [tail]
      exact reverseWord_append [j] v
    have result : fits (reverseWord v) := by simpa [v,eq] using selected
    have west : j = .west := by
      by_contra ne
      have notEast : j.reverseTurn ≠ .east := by
        intro h
        apply ne
        rw [← Junction.reverseTurn_reverseTurn j, h]
        rfl
      exact earlier i (by omega) (backwards ▸ extend (reverseWord v) j.reverseTurn notEast result)
    have read : w = u ++ Junction.west :: v := by
      rw [← west, ← tail]
      exact (List.take_append_drop i w).symm
    refine Or.inr ⟨u,v,read,result,fun p hp => earlier p ?_⟩
    change p ≤ (w.take i).length at hp
    have := List.length_take_le i w
    omega

/-- In a static fold the longest suffix that can expose its terminal
walls when read backwards starts at the beginning or just after a west turn. -/
theorem longest_terminally_exposed_suffix_after_west (w : List Junction) (first : Bool) :
    (∃ order : TunnelWallOrder first (reverseWord w).get, order.TerminalPageExposed) ∨
      ∃ u v : List Junction, w = u ++ Junction.west :: v ∧
        (∃ order : TunnelWallOrder first (reverseWord v).get, order.TerminalPageExposed) ∧
        ∀ i ≤ u.length, ¬ ∃ order : TunnelWallOrder first (reverseWord (w.drop i)).get, order.TerminalPageExposed := by
  apply longest_reverse_suffix_after_west (fun z => ∃ order : TunnelWallOrder first z.get, order.TerminalPageExposed)
  · have folded : FlatFoldable (Assignment.fromJunctions first ([] : List Junction).get) := by
      apply flatFoldable_of_no_east_before_west
      decide
    obtain ⟨order⟩ := (flatFoldable_iff_tunnelWallOrder _ _).mp folded
    exact ⟨order,fun k => Fin.elim0 k⟩
  · rintro u j ne ⟨layout,free⟩
    exact layout.exists_layout_append_no_east_of_terminal_page free (by simpa [ne] using Ne.symm ne)

/-- The same west-turn boundary holds for the longest reversed suffix
that admits an extreme endpoint in a checked drawing. -/
theorem longest_extreme_finish_suffix_after_west (w : List Junction) :
    let finishes (z : List Junction) := ∃ (pre : List RayDiagram.Run) (last : RayDiagram.Run),
      RayDiagram.check (pre ++ [last]) = true ∧ RayDiagram.word (pre ++ [last]) = z ∧
        ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left
    finishes (reverseWord w) ∨
      ∃ u v : List Junction, w = u ++ Junction.west :: v ∧ finishes (reverseWord v) ∧
        ∀ i ≤ u.length, ¬ finishes (reverseWord (w.drop i)) := by
  intro finishes
  apply longest_reverse_suffix_after_west finishes
  · exact ⟨[],⟨0,1,0,[]⟩,by decide,by decide,by simp⟩
  · rintro u j ne ⟨pre,last,checked,read,extreme⟩
    have avoids : Junction.east ∉ [j] := by simpa only [List.mem_singleton] using Ne.symm ne
    obtain ⟨earlier,ending,valid,label,outside⟩ :=
      RayDiagram.check_append_no_east_of_extreme_finish checked extreme [j] avoids
    exact ⟨earlier,ending,valid,label.trans (congrArg (· ++ [j]) read),outside⟩

/-- The two sides of a split have static layouts with exposed
terminal walls when read towards the split. -/
def HasTerminalExposureSplit (w : List Junction) : Prop :=
  ∃ (u v : List Junction) (leftPhase rightPhase : Bool),
    w = u ++ reverseWord v ∧
    (∃ left : TunnelWallOrder leftPhase u.get, left.TerminalPageExposed) ∧
    (∃ right : TunnelWallOrder rightPhase v.get, right.TerminalPageExposed)

theorem HasTerminalExposureSplit.of_splitPageExposed
    {u v : List Junction} {first : Bool} (layout : TunnelWallOrder first (u ++ v).get)
    (free : layout.SplitPageExposed) : HasTerminalExposureSplit (u ++ v) := by
  obtain ⟨left,phase,right⟩ := layout.exists_exposed_factors free
  exact ⟨u,reverseWord v,first,phase,by rw [reverseWord_reverseWord],left,right⟩

/-- An exposed column of a complete layout determines exposed factors
by taking the prefix and suffix at that column. -/
theorem HasTerminalExposureSplit.of_exposed_column {w : List Junction} {first : Bool}
    (layout : TunnelWallOrder first w.get) (p : Fin (w.length+1))
    (free : layout.SplitPageExposedAt p) : HasTerminalExposureSplit w := by
  let u := w.take p.val
  let v := w.drop p.val
  have read : u ++ v = w := List.take_append_drop _ _
  have atSplit : p.val = u.length := by
    have bound : p.val ≤ w.length := Nat.le_of_lt_succ p.isLt
    simp [u,min_eq_left bound]
  have transfer (word : List Junction) (q : Fin (word.length+1)) (eq : u ++ v = word)
      (seam : q.val = u.length) (order : TunnelWallOrder first word.get)
      (exposed : order.SplitPageExposedAt q) : HasTerminalExposureSplit word := by
    subst word
    have same : q = ⟨u.length,by simp⟩ := Fin.ext seam
    rw [same] at exposed
    exact HasTerminalExposureSplit.of_splitPageExposed order exposed
  exact transfer w p read atSplit layout free

/-- The separately exposed factors can be joined into a single stack
in which their shared column is exposed. -/
theorem HasTerminalExposureSplit.exists_exposed_column {w : List Junction} (split : HasTerminalExposureSplit w) :
    ∃ (first : Bool) (layout : TunnelWallOrder first w.get), ∃ p, layout.SplitPageExposedAt p := by
  obtain ⟨u,v,leftPhase,rightPhase,rfl,⟨left,leftFree⟩,⟨right,rightFree⟩⟩ := split
  obtain ⟨layout,free⟩ := exists_layout_join_with_exposed_split left right leftFree rightFree
  exact ⟨leftPhase,layout,_,free⟩

/-- The exposed orders of the factors assemble into a full static fold. -/
theorem HasTerminalExposureSplit.flatFoldable {w : List Junction} (split : HasTerminalExposureSplit w)
    (first : Bool) : FlatFoldable (Assignment.fromJunctions first w.get) := by
  obtain ⟨u,v,leftPhase,rightPhase,rfl,⟨left,leftFree⟩,⟨right,rightFree⟩⟩ := split
  have folded := flatFoldable_join_of_terminal_pages left right leftFree rightFree
  exact (flatFoldable_iff_word _ _ (Assignment.fromJunctions_decode first _)).mpr
    ((flatFoldable_iff_word _ _ (Assignment.fromJunctions_decode leftPhase _)).mp folded)

theorem HasTerminalExposureSplit.accepted {w : List Junction} (split : HasTerminalExposureSplit w)
    (finish : ∀ (u : List Junction) (phase : Bool),
      (∃ layout : TunnelWallOrder phase u.get, layout.TerminalPageExposed) →
      ∃ (pre : List RayDiagram.Run) (last : RayDiagram.Run),
        RayDiagram.check (pre ++ [last]) = true ∧ RayDiagram.word (pre ++ [last]) = u ∧
          ∀ s ∈ pre, if last.forward then s.right ≤ last.finish else last.finish ≤ s.left) :
    solveWordCached w = true := by
  obtain ⟨u,v,leftPhase,rightPhase,rfl,left,right⟩ := split
  obtain ⟨pre,a,validA,readA,extremeA⟩ := finish u leftPhase left
  obtain ⟨post,b,validB,readB,extremeB⟩ := finish v rightPhase right
  obtain ⟨runs,checked,read⟩ := RayDiagram.exists_check_splice_at_extreme_finish validA validB extremeA extremeB
  exact (AcceptedGap.solveWordCached_iff_diagram _).mpr ⟨runs, by rwa [readA, readB] at read, checked⟩

/-- An empty ceiling cut with at least two junctions on either side
reduces static foldability to capped drawings of strictly shorter words. -/
theorem _root_.MapFolding.ComponentAssembly.CeilingCut.flatFoldable_of_shorter_capped_orders
    {w : List Junction} {x : WordPoint w → Nat} {height : RunIndex w → Nat}
    {g : Gap w} (cut : CeilingCut x g)
    (order : RayDiagram.WordDrawingOrder x height) (injective : Function.Injective height)
    (checked : RayDiagram.check (RayDiagram.drawWord x height) = true)
    (leftSize : 2 ≤ g.val) (rightSize : g.val + 2 ≤ w.length)
    (smaller : ∀ short : List Junction, short.length < w.length → CheckedComponentOrders short)
    (first : Bool) : FlatFoldable (Assignment.fromJunctions first w.get) := by
  obtain ⟨left,right⟩ := cut.exists_extreme_finishes order injective checked
  have expose (u : List Junction) (small : u.length + 1 < w.length)
      (drawing : ∃ (pre : List RayDiagram.Run) (last : RayDiagram.Run),
        RayDiagram.check (pre ++ [last]) = true ∧ RayDiagram.word (pre ++ [last]) = u ∧
        ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left) :
      ∃ layout : TunnelWallOrder first u.get, layout.TerminalPageExposed := by
    obtain ⟨pre,last,valid,read,extreme⟩ := drawing
    have cap := smaller (RayDiagram.word (pre ++ [last]) ++ [Junction.west]) (by simpa [read] using small)
    exact read ▸ ComponentAssembly.terminal_page_exposed_of_extreme_finish first valid extreme cap
  have sizeLeft : (w.take g.val).length + 1 < w.length := by rw [List.length_take]; omega
  have sizeRight : (reverseWord (w.drop g.val)).length + 1 < w.length := by
    rw [reverseWord_length,List.length_drop]
    omega
  exact HasTerminalExposureSplit.flatFoldable
    ⟨w.take g.val,reverseWord (w.drop g.val),first,first,
      by rw [reverseWord_reverseWord,List.take_append_drop],
      expose _ sizeLeft left,expose _ sizeRight right⟩ first

/-- A static split with exposed ports and the construction of an
extreme checked endpoint for each exposed factor suffice for
completeness of the gluing search. -/
theorem solveAssignment_complete_of_terminal_exposure_splits
    (splits : ∀ w : List Junction, FlatFoldable (Assignment.fromJunctions false w.get) →
      HasTerminalExposureSplit w)
    (finish : ∀ (u : List Junction) (phase : Bool),
      (∃ layout : TunnelWallOrder phase u.get, layout.TerminalPageExposed) →
      ∃ (pre : List RayDiagram.Run) (last : RayDiagram.Run),
        RayDiagram.check (pre ++ [last]) = true ∧ RayDiagram.word (pre ++ [last]) = u ∧
          ∀ s ∈ pre, if last.forward then s.right ≤ last.finish else last.finish ≤ s.left) :
    ∀ {n : Nat} (mv : Assignment (n + 1)), FlatFoldable mv → solveAssignment mv = true := by
  apply solveAssignment_complete_iff_ray_endpoints.mpr
  intro w _ _ _ _ folded
  exact (splits w folded).accepted finish

/-- Appending a west turn allows the new tunnel to enclose all other
tunnels exactly when the old terminal walls are exposed on that page. -/
theorem exists_layout_spanning_west_finish_iff (first : Bool) (w : List Junction) :
    (∃ layout : TunnelWallOrder first (w ++ [Junction.west]).get,
      ∀ p ≠ Fin.last (w ++ [Junction.west]).length,
        InsideTunnel (wallInterval layout.wallRank p)
          (wallInterval layout.wallRank (Fin.last (w ++ [Junction.west]).length))) ↔
    (∃ layout : TunnelWallOrder first w.get, layout.TerminalPageExposed) := by
  let long := w ++ [Junction.west]
  have length : w.length + 1 = long.length := by simp [long]
  let labels (i : Fin (w.length + 1)) := long.get (i.cast length)
  have west : labels (Fin.last w.length) = .west := by
    simp [labels,long,List.get_eq_getElem,List.getElem_append_right]
  have read : labels ∘ Fin.castSucc = w.get := by
    funext i
    simpa only [labels, long, Function.comp_apply, List.get_eq_getElem, Fin.val_cast, Fin.val_castSucc] using
      (List.getElem_append_left (as := w) (bs := [Junction.west]) i.isLt)
  have transport {m n : Nat} (length : m = n) (word : Fin n → Junction) :
      (∃ layout : TunnelWallOrder first word, ∀ p ≠ Fin.last n,
        InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank (Fin.last n))) ↔
      (∃ layout : TunnelWallOrder first (fun j : Fin m => word (j.cast length)), ∀ p ≠ Fin.last m,
        InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank (Fin.last m))) := by
    subst n
    exact Iff.rfl
  exact (transport length long.get).trans (read ▸ exists_enclosing_terminal_west_iff west)

private theorem enclosing_west_iff_terminal_exposure (w : List Junction) :
    TurnContraction.HasEnclosingEnd (w ++ [Junction.west]).get true ↔
      ∃ (first : Bool) (layout : TunnelWallOrder first w.get), layout.TerminalPageExposed := by
  constructor
  · rintro ⟨first, layout, encloses⟩
    exact ⟨first,(exists_layout_spanning_west_finish_iff first w).mp ⟨layout,encloses⟩⟩
  · rintro ⟨first, layout, exposed⟩
    exact ⟨first,(exists_layout_spanning_west_finish_iff first w).mpr ⟨layout,exposed⟩⟩

/-- Inserting or deleting an equal pair of turns preserves the existence
of a static order with exposed terminal walls. -/
theorem terminalExposure_turn_pair_iff (leading trailing : List Junction) (east : Bool) :
    (∃ (first : Bool) (layout : TunnelWallOrder first (leading ++ (TurnContraction.turnPair east ++ trailing)).get),
      layout.TerminalPageExposed) ↔
    (∃ (first : Bool) (layout : TunnelWallOrder first (leading ++ trailing).get), layout.TerminalPageExposed) := by
  simp only [← enclosing_west_iff_terminal_exposure]
  repeat rw [List.append_assoc]
  exact TurnContraction.enclosingEnd_turn_pair_iff (trailing := trailing ++ [Junction.west]) (by simp) east

/-- A final west turn preserves and reflects terminal exposure. Adding
it twice cannot restore exposure, because an equal-turn pair can be
removed with the enclosing terminal cap in place. -/
theorem terminalExposure_append_west_iff (w : List Junction) :
    (∃ (first : Bool) (layout : TunnelWallOrder first (w ++ [Junction.west]).get), layout.TerminalPageExposed) ↔
      (∃ (first : Bool) (layout : TunnelWallOrder first w.get), layout.TerminalPageExposed) := by
  constructor
  · rintro ⟨first,layout,free⟩
    have expanded : ∃ (first : Bool) (layout : TunnelWallOrder first
        ((w ++ [Junction.west]) ++ [Junction.west]).get), layout.TerminalPageExposed :=
      ⟨first,layout.exists_layout_append_no_east_of_terminal_page free (by decide)⟩
    rw [List.append_assoc] at expanded
    have short := (terminalExposure_turn_pair_iff w [] false).mp expanded
    rwa [List.append_nil] at short
  · rintro ⟨first,layout,free⟩
    exact ⟨first,layout.exists_layout_append_no_east_of_terminal_page free (by decide)⟩

/-- The pair may be restored in either factor of an exposed split,
including at the split itself. -/
theorem HasTerminalExposureSplit.insert_turn_pair {leading trailing : List Junction}
    (split : HasTerminalExposureSplit (leading ++ trailing)) (east : Bool) :
    HasTerminalExposureSplit (leading ++ (TurnContraction.turnPair east ++ trailing)) := by
  obtain ⟨u,v,leftPhase,rightPhase,read,⟨left,leftFree⟩,⟨right,rightFree⟩⟩ := split
  rcases List.append_eq_append_iff.mp read with ⟨mid,rfl,tail⟩ | ⟨mid,rfl,tail⟩
  · obtain ⟨phase,exposed⟩ := (terminalExposure_turn_pair_iff leading mid east).mpr
      ⟨leftPhase,left,leftFree⟩
    exact ⟨_,v,phase,rightPhase,by simp only [tail,List.append_assoc],exposed,⟨right,rightFree⟩⟩
  · have readRight : v = reverseWord trailing ++ reverseWord mid := by
      rw [← reverseWord_append, ← tail, reverseWord_reverseWord]
    have original : ∃ (phase : Bool) (order : TunnelWallOrder phase
        (reverseWord trailing ++ reverseWord mid).get), order.TerminalPageExposed :=
      readRight ▸ ⟨rightPhase,right,rightFree⟩
    obtain ⟨phase,exposed⟩ := (terminalExposure_turn_pair_iff (reverseWord trailing)
      (reverseWord mid) (!east)).mpr original
    refine ⟨u,_,leftPhase,phase,?_,⟨left,leftFree⟩,exposed⟩
    simp only [reverseWord_append, reverseWord_reverseWord, TurnContraction.reverse_turnPair,
      Bool.not_not,List.append_assoc]

/-- Deleting an initial part of a static fold preserves exposure of its
terminal walls. The starting seam phase may change. -/
theorem terminalExposure_of_suffix {u v : List Junction}
    (exposed : ∃ (first : Bool) (layout : TunnelWallOrder first (u ++ v).get), layout.TerminalPageExposed) :
    ∃ (first : Bool) (layout : TunnelWallOrder first v.get), layout.TerminalPageExposed := by
  obtain ⟨first, layout, clear⟩ := exposed
  let interval : JunctionInterval (u ++ v).length v.length := ⟨u.length, by simp⟩
  let old := TunnelInsertion.PartialWallOrder.restrict layout interval.columns
  have read : interval.letters (u ++ v).get = v.get := by
    funext j
    simp only [JunctionInterval.letters, Function.comp_apply, JunctionInterval.junction,
      interval, List.get_eq_getElem]
    rw [List.getElem_append_right (by omega : u.length ≤ u.length + j.val)]
    simp
  have free (a : Bool) : old.Exposed ((interval.start + v.length) % 2)
      (interval.wall (a, Fin.last v.length)) := by
    intro k _ side b
    have endGap : interval.gap (Fin.last v.length) = Fin.last (u ++ v).length := by
      apply Fin.ext
      simp [JunctionInterval.gap,interval]
    have page : k.val % 2 = (u ++ v).length % 2 := by simpa [interval] using side
    simpa only [old, TunnelInsertion.PartialWallOrder.restrict, JunctionInterval.wall, endGap] using
      clear k page a b
  obtain ⟨result,resultFree⟩ := interval.exists_layout_with_terminal_page old free
  have extracted : ∃ (phase : Bool) (result : TunnelWallOrder phase (interval.letters (u ++ v).get)),
      result.TerminalPageExposed := ⟨_,result,resultFree⟩
  rwa [read] at extracted

/-- A turn prepended at the other end preserves terminal exposure.
Insert two copies and restrict to the suffix beginning at the second. -/
theorem terminalExposure_prepend_turn {w : List Junction} {j : Junction}
    (turn : j.switchWalls = false)
    (exposed : ∃ (first : Bool) (layout : TunnelWallOrder first w.get), layout.TerminalPageExposed) :
    ∃ (first : Bool) (layout : TunnelWallOrder first (j :: w).get), layout.TerminalPageExposed := by
  have doubled (east : Bool) := (terminalExposure_turn_pair_iff [] w east).mpr exposed
  cases j with
  | east => exact terminalExposure_of_suffix (u := [Junction.east]) (doubled true)
  | west => exact terminalExposure_of_suffix (u := [Junction.west]) (doubled false)
  | north | south => simp [Junction.switchWalls] at turn

theorem HasTerminalExposureSplit.prepend_turn {w : List Junction} {j : Junction}
    (split : HasTerminalExposureSplit w) (turn : j.switchWalls = false) :
    HasTerminalExposureSplit (j :: w) := by
  obtain ⟨u,v,leftPhase,rightPhase,rfl,left,right⟩ := split
  obtain ⟨phase,free⟩ := terminalExposure_prepend_turn turn ⟨leftPhase,left⟩
  exact ⟨j :: u,v,phase,rightPhase,rfl,free,right⟩

theorem HasTerminalExposureSplit.append_turn {w : List Junction} {j : Junction}
    (split : HasTerminalExposureSplit w) (turn : j.switchWalls = false) :
    HasTerminalExposureSplit (w ++ [j]) := by
  obtain ⟨u,v,leftPhase,rightPhase,rfl,left,right⟩ := split
  obtain ⟨phase,free⟩ := terminalExposure_prepend_turn
    (show j.reverseTurn.switchWalls = false by simpa using turn) ⟨rightPhase,right⟩
  refine ⟨u,j.reverseTurn :: v,leftPhase,phase,?_,left,free⟩
  rw [show j.reverseTurn :: v = [j.reverseTurn] ++ v by rfl,reverseWord_append,List.append_assoc]
  simp [reverseWord]

private theorem empty_terminalExposure :
    ∃ layout : TunnelWallOrder false ([] : List Junction).get, layout.TerminalPageExposed := by
  have folded : FlatFoldable (Assignment.fromJunctions false ([] : List Junction).get) := by
    apply flatFoldable_of_no_east_before_west
    decide
  obtain ⟨layout⟩ := (flatFoldable_iff_tunnelWallOrder _ _).mp folded
  exact ⟨layout,fun k => Fin.elim0 k⟩

private theorem empty_hasTerminalExposureSplit : HasTerminalExposureSplit [] :=
  ⟨[],[],false,false,rfl,empty_terminalExposure,empty_terminalExposure⟩

/-- In a word with all west turns before all east turns, the longest
exposed reversed suffix leaves a prefix with no east turns. -/
theorem HasTerminalExposureSplit.of_no_east_before_west {w : List Junction}
    (noValley : ¬ [Junction.east,Junction.west] <+ w) : HasTerminalExposureSplit w := by
  rcases longest_terminally_exposed_suffix_after_west w false with start | ⟨u,v,rfl,right,_⟩
  · exact ⟨[],reverseWord w,false,false,by simp,empty_terminalExposure,start⟩
  · have noEast : .east ∉ u ++ [Junction.west] := by
      intro present
      have inside : .east ∈ u := (List.mem_append.mp present).resolve_right (by decide)
      have one : [Junction.east] <+ u := List.singleton_sublist.mpr inside
      have two : [Junction.west] <+ .west :: v := (List.nil_sublist v).cons_cons _
      exact noValley (one.append two)
    obtain ⟨layout,free⟩ := empty_terminalExposure
    have left := layout.exists_layout_append_no_east_of_terminal_page free
      (suffix := u ++ [Junction.west]) noEast
    exact ⟨u ++ [Junction.west],reverseWord v,false,false,by simp [List.append_assoc],
      by simpa only [List.nil_append] using left,right⟩

private theorem HasTerminalExposureSplit.reverse {w : List Junction} (split : HasTerminalExposureSplit w) :
    HasTerminalExposureSplit (reverseWord w) := by
  obtain ⟨u,v,leftPhase,rightPhase,rfl,left,right⟩ := split
  exact ⟨v,u,rightPhase,leftPhase,by rw [reverseWord_append,reverseWord_reverseWord],right,left⟩

/-- Initial exposure supplies an exposed split at the first column. -/
theorem HasTerminalExposureSplit.of_initial_page {w : List Junction} {first : Bool}
    (layout : TunnelWallOrder first w.get) (free : layout.InitialPageExposed) :
    HasTerminalExposureSplit w := by
  let order : TunnelWallOrder first (([] : List Junction) ++ w).get := layout
  refine HasTerminalExposureSplit.of_splitPageExposed order (fun k side a b => ?_)
  rcases side with ⟨earlier,_⟩ | ⟨_,later⟩
  · exact (Nat.not_lt_zero _ earlier).elim
  · have zero : (⟨([] : List Junction).length, by simp⟩ :
        Fin ((([] : List Junction) ++ w).length + 1)) = 0 := Fin.ext (by simp)
    have label : (([] : List Junction) ++ w).get k = w.get k := by
      cases w <;> rfl
    have linkEq : StackAssembly.link (([] : List Junction) ++ w).get k b =
        StackAssembly.link w.get k b := by
      unfold StackAssembly.link
      rw [label]
    simpa only [zero,order,linkEq] using free k later a b

private theorem no_east_in_reverseWord {w : List Junction} (noWest : .west ∉ w) :
    .east ∉ reverseWord w := by
  intro present
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp present
  have west : j = .west := by
    simpa only [Junction.reverseTurn_reverseTurn,show Junction.east.reverseTurn = .west from rfl]
      using congrArg Junction.reverseTurn eq
  exact noWest (west ▸ List.mem_reverse.mp hj)

/-- Two exposed factors can absorb a word whose west turns precede its
east turns. The two factors are read toward the resulting split. -/
theorem HasTerminalExposureSplit.of_exposed_peak {u middle v : List Junction}
    {leftPhase rightPhase : Bool}
    (left : ∃ layout : TunnelWallOrder leftPhase u.get, layout.TerminalPageExposed)
    (right : ∃ layout : TunnelWallOrder rightPhase v.get, layout.TerminalPageExposed)
    (noValley : ¬ [Junction.east,Junction.west] <+ middle) :
    HasTerminalExposureSplit ((u ++ middle) ++ reverseWord v) := by
  obtain ⟨up,down,rfl,noEast,noWest⟩ := split_west_then_east noValley
  obtain ⟨left,freeLeft⟩ := left
  obtain ⟨right,freeRight⟩ := right
  refine ⟨u ++ up,v ++ reverseWord down,leftPhase,rightPhase,?_,
    left.exists_layout_append_no_east_of_terminal_page freeLeft noEast,
    right.exists_layout_append_no_east_of_terminal_page freeRight (no_east_in_reverseWord noWest)⟩
  simp only [reverseWord_append,reverseWord_reverseWord,List.append_assoc]

private theorem terminalExposure_of_no_east {w : List Junction} (noEast : .east ∉ w) :
    ∃ layout : TunnelWallOrder false w.get, layout.TerminalPageExposed := by
  obtain ⟨base,free⟩ := empty_terminalExposure
  exact base.exists_layout_append_no_east_of_terminal_page free noEast

private theorem terminalExposure_of_matched_valley {left middle : List RayMatching.Ray}
    (right : List RayMatching.Ray) (starts : left ≠ []) {net : Int}
    (fit : RayMatching.Arrangable 0 net left.reverse middle) :
    ∃ layout : TunnelWallOrder false
      (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels right).get,
      layout.TerminalPageExposed := by
  obtain ⟨⟨pre,last,read,checked,highest⟩,_⟩ := valley_arrangement_has_diagram_and_stack right starts fit
  exact (valley_terminal_exposure_iff_highest_finish false left middle right starts).mpr
    ⟨pre,last,checked,read,highest⟩

private theorem terminalExposure_of_matched_valley_at_west {left middle : List RayMatching.Ray}
    (starts : left ≠ []) {net : Int} (fit : RayMatching.Arrangable 0 net left.reverse middle) :
    ∃ layout : TunnelWallOrder false (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west]).get,
      layout.TerminalPageExposed := by
  have result := terminalExposure_of_matched_valley [] starts fit
  change ∃ layout : TunnelWallOrder false
    ((valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west]) ++ []).get,
    layout.TerminalPageExposed at result
  rwa [List.append_nil] at result

private theorem no_west_in_ray_labels (rays : List RayMatching.Ray) : .west ∉ valleyLabels rays := by
  intro present
  obtain ⟨r,_,eq⟩ := List.mem_map.mp present
  cases r <;> cases eq

theorem ArrangedValleyContinuation.hasTerminalExposureSplit {w : List Junction}
    (shape : ArrangedValleyContinuation w) : HasTerminalExposureSplit w := by
  obtain ⟨left,middle,tail,_,starts,fit,noValley,read | read⟩ := shape
  · rw [read]
    have split := HasTerminalExposureSplit.of_exposed_peak (v := [])
      (terminalExposure_of_matched_valley_at_west starts fit) empty_terminalExposure noValley
    rwa [show reverseWord [] = [] from rfl,List.append_nil] at split
  · have split := HasTerminalExposureSplit.of_exposed_peak (v := [])
      (terminalExposure_of_matched_valley_at_west starts fit) empty_terminalExposure noValley
    rw [show reverseWord [] = [] from rfl,List.append_nil,← read] at split
    simpa only [reverseWord_reverseWord] using split.reverse

theorem ArrangedValleySplice.hasTerminalExposureSplit {w : List Junction}
    (shape : ArrangedValleySplice w) : HasTerminalExposureSplit w := by
  obtain ⟨left,leftMiddle,right,rightMiddle,middle,_,_,starts,ends,l,r,noValley,rfl⟩ := shape
  exact HasTerminalExposureSplit.of_exposed_peak
    (terminalExposure_of_matched_valley_at_west starts l) (terminalExposure_of_matched_valley_at_west ends r) noValley

private theorem valley_hasTerminalExposureSplit_of_match {left middle : List RayMatching.Ray}
    (right : List RayMatching.Ray) (starts : left ≠ []) {net : Int}
    (fit : RayMatching.Arrangable 0 net left.reverse middle) :
    HasTerminalExposureSplit (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels right) := by
  have ending := terminalExposure_of_matched_valley right starts fit
  exact ⟨_,[],false,false,by simp [reverseWord],ending,empty_terminalExposure⟩

/-- A ray-bounded two-turn valley has a terminally exposed order in at
least one traversal direction. The full match on one arm supplies it. -/
theorem HasTerminalExposureSplit.of_ray_bounded_valley
    (left middle right : List RayMatching.Ray) (starts : left ≠ []) (ends : right ≠ [])
    (folded : FlatFoldable (Assignment.fromJunctions false
      (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels right).get)) :
    HasTerminalExposureSplit (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels right) := by
  have checked := solveWordCached_complete_of_valley false left middle right starts ends folded
  rcases (solveWordCached_iff_arrangable_valley left middle right starts ends).mp checked with ⟨_,fit⟩ | ⟨_,fit⟩
  · exact valley_hasTerminalExposureSplit_of_match right starts fit
  · have startsReverse : right.reverse ≠ [] := by simpa using ends
    have reversed := (valley_hasTerminalExposureSplit_of_match left.reverse startsReverse
      (by simpa using fit)).reverse
    have labels (rs : List RayMatching.Ray) : reverseWord (valleyLabels rs) = valleyLabels rs.reverse :=
      reverseWord_ray_labels rs
    have east : reverseWord [Junction.east] = [Junction.west] := rfl
    have west : reverseWord [Junction.west] = [Junction.east] := rfl
    simpa only [reverseWord_append, labels, east, west, List.reverse_reverse, List.append_assoc] using reversed

private theorem HasTerminalExposureSplit.of_few_turns_and_ray_ends {w : List Junction}
    (few : (w.filter (fun j => !j.switchWalls)).length ≤ 2)
    (firstRay : w.head?.any Junction.switchWalls = true)
    (lastRay : w.getLast?.any Junction.switchWalls = true)
    (valley : [Junction.east,Junction.west] <+ w)
    (folded : FlatFoldable (Assignment.fromJunctions false w.get)) : HasTerminalExposureSplit w := by
  obtain ⟨left,middle,right,rfl⟩ := exists_valley_labels_of_at_most_two_turns w few valley
  have starts : left ≠ [] := by
    rintro rfl
    simp [valleyLabels,Junction.switchWalls] at firstRay
  have ends : right ≠ [] := by
    rintro rfl
    change ((valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west]) ++ []).getLast?.any
      Junction.switchWalls = true at lastRay
    rw [List.append_nil,List.getLast?_append_of_ne_nil _ (by simp : [Junction.west] ≠ [])] at lastRay
    cases lastRay
  exact HasTerminalExposureSplit.of_ray_bounded_valley left middle right starts ends folded

/-- An anchored left match splits the word at its last east turn.
A nested right match instead exposes the initial walls. -/
theorem HasTerminalExposureSplit.of_three_alternating_turns
    (left middle ascent right : List RayMatching.Ray) (starts : left ≠ []) (ends : right ≠ [])
    (folded : FlatFoldable (Assignment.fromJunctions false
      (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels ascent ++
        [Junction.east] ++ valleyLabels right).get)) :
    HasTerminalExposureSplit (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
      valleyLabels ascent ++ [Junction.east] ++ valleyLabels right) := by
  rcases three_turn_rays_matches_of_flatFoldable false left middle ascent right starts ends folded with
    ⟨_,leftFit⟩ | ⟨pre,underLast,beyondLast,rfl,fitLast,fitAscent⟩
  · have noValley : ¬ [Junction.east,Junction.west] <+ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right := by
      intro bad
      have mem := bad.subset (by simp : Junction.west ∈ [Junction.east,Junction.west])
      simp [List.mem_append,no_west_in_ray_labels] at mem
    exact ArrangedValleyContinuation.hasTerminalExposureSplit
      ⟨left,middle,_,_,starts,leftFit,noValley,Or.inl (by simp only [List.append_assoc])⟩
  · obtain ⟨suffix,clear⟩ := exposed_suffix_of_three_turn_rays_nested_match false
      left pre underLast beyondLast ascent right ends fitLast fitAscent
    obtain ⟨layout,free⟩ := suffix.complete_with_initial_page clear
    exact HasTerminalExposureSplit.of_initial_page layout free

theorem ArrangedNestedValleyPrefix.hasTerminalExposureSplit {w : List Junction}
    (shape : ArrangedNestedValleyPrefix w) : HasTerminalExposureSplit w := by
  obtain ⟨leading,pre,underLast,beyondLast,ascent,right,clear,marked,fitLast,fitAscent,read⟩ := shape
  let core : List Junction := [Junction.east] ++ valleyLabels (pre ++ (underLast ++ beyondLast)) ++
    [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right
  have orders (phase : Bool) : ∃ suffix : TunnelInsertion.ExposedSuffixOrder phase core.get,
      ∀ j : Fin core.length, j.val < suffix.start → core.get j ≠ .west :=
    exposed_suffix_of_three_turn_rays_nested_match phase [] pre underLast beyondLast ascent right
      marked fitLast fitAscent
  obtain ⟨layout,exposed⟩ :=
    TunnelInsertion.ExposedSuffixOrder.initially_exposed_of_prepend_no_west false leading core clear orders
  have split := HasTerminalExposureSplit.of_initial_page layout exposed
  rcases read with read | read
  · have eq : w = leading ++ core := by simpa only [core,List.append_assoc] using read
    exact eq.symm ▸ split
  · have eq : reverseWord w = leading ++ core := by simpa only [core,List.append_assoc] using read
    rw [← eq] at split
    simpa only [reverseWord_reverseWord] using split.reverse

theorem ArrangedRightValleyPrefix.hasTerminalExposureSplit {w : List Junction}
    (shape : ArrangedRightValleyPrefix w) : HasTerminalExposureSplit w := by
  obtain ⟨leading,pre,suffix,right,_,clear,marked,zero,fit,read⟩ := shape
  let core : List Junction := [Junction.east] ++ valleyLabels (pre ++ suffix) ++ [Junction.west,Junction.east] ++ valleyLabels right
  have orders (phase : Bool) : ∃ order : TunnelInsertion.ExposedSuffixOrder phase core.get,
      ∀ j : Fin core.length, j.val < order.start → core.get j ≠ .west :=
    exposed_suffix_of_three_turn_valley_right_match phase [] pre suffix right marked zero fit
  obtain ⟨layout,exposed⟩ :=
    TunnelInsertion.ExposedSuffixOrder.initially_exposed_of_prepend_no_west false leading core clear orders
  have split := HasTerminalExposureSplit.of_initial_page layout exposed
  rcases read with read | read
  · have eq : w = leading ++ core := by simpa only [core,List.append_assoc] using read
    exact eq.symm ▸ split
  · have eq : reverseWord w = leading ++ core := by simpa only [core,List.append_assoc] using read
    rw [← eq] at split
    simpa only [reverseWord_reverseWord] using split.reverse

private theorem reverseWord_ray_endpoints {w : List Junction}
    (first : w.head?.any Junction.switchWalls = true)
    (last : w.getLast?.any Junction.switchWalls = true) :
    (reverseWord w).head?.any Junction.switchWalls = true ∧
      (reverseWord w).getLast?.any Junction.switchWalls = true := by
  constructor
  · rw [reverseWord,List.head?_map,List.head?_reverse]
    simpa only [Option.any_map,Function.comp_def,Junction.switchWalls_reverseTurn] using last
  · rw [reverseWord,List.getLast?_map,List.getLast?_reverse]
    simpa only [Option.any_map,Function.comp_def,Junction.switchWalls_reverseTurn] using first

/-- Three alternating turns with marked ends are covered by the split
construction, in either traversal direction. -/
theorem AlternatingThreeTurnValley.hasTerminalExposureSplit {w : List Junction}
    (shape : AlternatingThreeTurnValley w) (first : w.head?.any Junction.switchWalls = true)
    (last : w.getLast?.any Junction.switchWalls = true)
    (folded : FlatFoldable (Assignment.fromJunctions false w.get)) :
    HasTerminalExposureSplit w := by
  obtain ⟨left,middle,ascent,right,read⟩ := shape
  let target : List Junction := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
    valleyLabels ascent ++ [Junction.east] ++ valleyLabels right
  have construct (first : target.head?.any Junction.switchWalls = true)
      (last : target.getLast?.any Junction.switchWalls = true)
      (valid : FlatFoldable (Assignment.fromJunctions false target.get)) :
      HasTerminalExposureSplit target := by
    have starts : left ≠ [] := by
      rintro rfl
      simp [target,valleyLabels,Junction.switchWalls] at first
    have ends : right ≠ [] := by
      rintro rfl
      change ((valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
        valleyLabels ascent ++ [Junction.east]) ++ []).getLast?.any Junction.switchWalls = true at last
      rw [List.append_nil,List.getLast?_append_of_ne_nil _ (by simp : [Junction.east] ≠ [])] at last
      cases last
    exact HasTerminalExposureSplit.of_three_alternating_turns left middle ascent right starts ends valid
  change w = target ∨ reverseWord w = target at read
  rcases read with eq | eq
  · subst w
    exact construct first last folded
  · have ends := reverseWord_ray_endpoints first last
    have valid := (flatFoldable_iff_reverseWord false w).mp folded
    have split := construct (eq ▸ ends.1) (eq ▸ ends.2) (eq ▸ valid)
    rw [← eq] at split
    simpa only [reverseWord_reverseWord] using split.reverse

/-- To normalize a static fold to an exposed split, it suffices to
consider reduced ray-ended valleys outside the anchored continuation,
nested match, and alternating three-turn cases and without long
alternating ray runs. -/
theorem flatFoldable_hasTerminalExposureSplit_iff_reduced_valleys :
    (∀ w : List Junction, FlatFoldable (Assignment.fromJunctions false w.get) → HasTerminalExposureSplit w) ↔
    (∀ w : List Junction, TurnContraction.NoEqualTurnPair w →
      w.head?.any Junction.switchWalls = true → w.getLast?.any Junction.switchWalls = true →
      [Junction.east,Junction.west] <+ w → ¬ [Junction.east,Junction.west] <:+: w →
      2 < (w.filter (fun j => !j.switchWalls)).length → ¬ HasLongAlternatingRayRun w →
      ¬ (ArrangedValleyContinuation w ∨ ArrangedValleySplice w ∨ ArrangedNestedValleyPrefix w ∨
        ArrangedRightValleyPrefix w ∨ AlternatingThreeTurnValley w) →
      FlatFoldable (Assignment.fromJunctions false w.get) → HasTerminalExposureSplit w) := by
  classical
  refine ⟨fun all w _ _ _ _ _ _ _ _ => all w,fun critical w => ?_⟩
  induction w using (measure (fun w : List Junction => w.length)).wf.induction with
  | h w ih =>
    intro folded
    by_cases long : HasLongAlternatingRayRun w
    · obtain ⟨leading,trailing,ray,n,rfl,many⟩ := long
      let short := leading ++ RayDiagram.alternatingRayWord ray n ++ trailing
      have smaller : short.length < (leading ++ RayDiagram.alternatingRayWord ray (n+2) ++ trailing).length := by
        simp [short]
      have contracted := flatFoldable_shorten_alternating_rays false leading trailing ray n many folded
      obtain ⟨phase,order,p,free⟩ := (ih short smaller contracted).exists_exposed_column
      obtain ⟨layout,atSplit,exposed⟩ := exists_exposed_split_expand_alternating_rays
        phase leading trailing ray n many ⟨order,p,free⟩
      exact HasTerminalExposureSplit.of_exposed_column layout atSplit exposed
    by_cases reduced : TurnContraction.NoEqualTurnPair w
    · by_cases valley : [Junction.east,Junction.west] <+ w
      swap
      · exact HasTerminalExposureSplit.of_no_east_before_west valley
      cases w with
      | nil => exact empty_hasTerminalExposureSplit
      | cons j tail =>
        by_cases head : j.switchWalls = true
        · by_cases last : (j :: tail).getLast?.any Junction.switchWalls = true
          · have first : (j :: tail).head?.any Junction.switchWalls = true := head
            by_cases few : ((j :: tail).filter (fun j => !j.switchWalls)).length ≤ 2
            · exact HasTerminalExposureSplit.of_few_turns_and_ray_ends few first last valley folded
            by_cases known : ArrangedValleyContinuation (j :: tail) ∨ ArrangedValleySplice (j :: tail) ∨
                ArrangedNestedValleyPrefix (j :: tail) ∨ ArrangedRightValleyPrefix (j :: tail) ∨
                AlternatingThreeTurnValley (j :: tail)
            · rcases known with continuation | splice | nested | right | alternating
              · exact continuation.hasTerminalExposureSplit
              · exact splice.hasTerminalExposureSplit
              · exact nested.hasTerminalExposureSplit
              · exact right.hasTerminalExposureSplit
              · exact alternating.hasTerminalExposureSplit first last folded
            have noObstruction : ¬ RayBoundedAlternatingValleys (j :: tail) :=
              fun bad => bad.not_flatFoldable false folded
            exact critical (j :: tail) reduced first last valley
              (RayBoundedAlternatingValleys.not_infix_east_west noObstruction reduced (List.infix_refl _) first last)
              (Nat.lt_of_not_ge few) long known folded
          · let pre := (j :: tail).dropLast
            let endLetter := (j :: tail).getLast (by simp)
            have read : pre ++ [endLetter] = j :: tail := List.dropLast_append_getLast _
            have turn : endLetter.switchWalls = false := by
              cases h : endLetter.switchWalls
              · rfl
              · exfalso
                apply last
                rw [← read,List.getLast?_append_of_ne_nil _ (by simp)]
                exact h
            have size : pre.length < (j :: tail).length := by
              have len := congrArg List.length read
              simp only [List.length_append,List.length_singleton] at len
              omega
            have shorter := flatFoldable_of_append false pre [endLetter] (read.symm ▸ folded)
            exact read ▸ (ih pre size shorter).append_turn turn
        · have original : FlatFoldable (Assignment.fromJunctions false ([j] ++ (tail ++ [])).get) := by
            rw [List.append_nil]
            exact folded
          have shorter := flatFoldable_of_factor false [j] tail [] original
          exact (ih tail (Nat.lt_succ_self _) shorter).prepend_turn (Bool.eq_false_iff.mpr head)
    · obtain ⟨leading,trailing,east,rfl⟩ := not_not.mp reduced
      have small : (leading ++ trailing).length < (leading ++ (TurnContraction.turnPair east ++ trailing)).length := by
        simp [TurnContraction.turnPair]
      have contracted := TurnContraction.flatFoldable_contract_turn_pair false leading trailing east folded
      exact (ih (leading ++ trailing) small contracted).insert_turn_pair east

private theorem noEqualTurnPair_snoc {w : List Junction} {j : Junction}
    (reduced : TurnContraction.NoEqualTurnPair w)
    (different : w.getLast? = some j → j.switchWalls = true) :
    TurnContraction.NoEqualTurnPair (w ++ [j]) := by
  rintro ⟨leading,trailing,east,read⟩
  let turn := if east then Junction.east else .west
  have kind : turn.switchWalls = false := by cases east <;> rfl
  have found : [turn,turn] <:+: w ++ [j] := ⟨leading,trailing,by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using read.symm⟩
  rcases List.infix_append_iff_ne_nil.mp found with old | singleton | ⟨u,v,_,vNonempty,eq,tail,front⟩
  · obtain ⟨pre,post,read⟩ := old
    exact reduced ⟨pre,post,east,by simpa only [List.append_assoc,List.cons_append,List.nil_append] using read.symm⟩
  · have bound := singleton.length_le
    simp at bound
  · have vOne : v = [j] := by
      obtain ⟨k,rest,rfl⟩ := List.exists_cons_of_ne_nil vNonempty
      obtain ⟨after,same⟩ := List.prefix_iff_exists_eq_append.mp front
      have size := front.length_le
      simp only [List.length_cons,List.length_nil] at size
      have empty : rest = [] := List.length_eq_zero_iff.mp (by omega)
      have letter : j = k := by simpa only [List.cons_append,List.head?_cons,Option.some.injEq] using congrArg List.head? same
      rw [empty,letter]
    rw [vOne] at eq
    have label : turn = j := by
      simpa using congrArg List.getLast? eq
    have join : u ++ [j] = [j] ++ [j] := by
      change u ++ [j] = [j,j]
      simpa only [label] using eq.symm
    have uOne := List.append_cancel_right join
    rw [uOne] at tail
    exact Bool.false_ne_true ((label ▸ kind).symm.trans (different
      (List.singleton_suffix_iff_getLast?_eq_some.mp tail)))

private theorem head_ray_snoc {w : List Junction} (j : Junction)
    (head : w.head?.any Junction.switchWalls = true) :
    (w ++ [j]).head?.any Junction.switchWalls = true := by
  cases w with
  | nil => cases head
  | cons a w => exact head

/-- Exposure allows a terminal ray to be added. The resulting ray-bounded
fold rules out an adjacent east and west in the original reduced word. -/
theorem terminalExposure_not_infix_east_west {w : List Junction}
    (reduced : TurnContraction.NoEqualTurnPair w)
    (head : w.head?.any Junction.switchWalls = true)
    (exposed : ∃ (first : Bool) (layout : TunnelWallOrder first w.get), layout.TerminalPageExposed) :
    ¬ [Junction.east,Junction.west] <:+: w := by
  obtain ⟨first,layout,free⟩ := exposed
  have carried := layout.flatFoldable_append_no_east_of_terminal_page free
    (suffix := [Junction.north]) (by decide)
  have noValley : ¬ RayBoundedAlternatingValleys (w ++ [Junction.north]) :=
    fun impossible => impossible.not_flatFoldable first carried
  have lastRay : (w ++ [Junction.north]).getLast?.any Junction.switchWalls = true := by
    rw [List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  have clear := RayBoundedAlternatingValleys.not_infix_east_west noValley
    (noEqualTurnPair_snoc reduced (fun _ => rfl)) (List.infix_refl _)
    (head_ray_snoc .north head) lastRay
  exact fun valley => clear (List.infix_append_of_infix_left valley)

/-- The final letter of a reduced exposed word with an initial ray
cannot be east. Appending west would create a forbidden adjacent pair. -/
theorem terminalExposure_not_last_east {w : List Junction}
    (reduced : TurnContraction.NoEqualTurnPair w)
    (head : w.head?.any Junction.switchWalls = true)
    (exposed : ∃ (first : Bool) (layout : TunnelWallOrder first w.get), layout.TerminalPageExposed) :
    w.getLast? ≠ some .east := by
  intro last
  have extended := (terminalExposure_append_west_iff w).mpr exposed
  have reduced' := noEqualTurnPair_snoc reduced
    (j := Junction.west) (fun same => by rw [last] at same; cases same)
  have clear := terminalExposure_not_infix_east_west reduced' (head_ray_snoc .west head) extended
  obtain ⟨pre,rfl⟩ := List.suffix_iff_exists_eq_append.mp
    (List.singleton_suffix_iff_getLast?_eq_some.mpr last)
  exact clear ⟨pre,[],by simp [List.append_assoc]⟩

open RayDiagram RayMatching in
/-- A rightward highest run can receive any ray suffix beyond the
earlier runs while leaving its left endpoint and the earlier runs fixed. -/
private theorem append_rays_to_highest_forward_run {before : List Run} {last : Run}
    (valid : check (before ++ [last]) = true)
    (highest : ∀ s ∈ before, s.height < last.height)
    (heading : last.forward = true) (rays : List Ray) :
    ∃ (ending : RayDiagram.Run), check (before ++ [ending]) = true ∧
      word (before ++ [ending]) = word (before ++ [last]) ++ valleyLabels rays ∧
      ending.left = last.left ∧ ending.forward = true ∧
      (∀ s ∈ before, s.height < ending.height) ∧
      (∀ s ∈ before, s.right < ending.finish) := by
  let limit := max last.finish ((before.map Run.right).toFinset.sup id) + 1
  have covers (s : Run) (mem : s ∈ before) : s.right < limit := by
    have le : s.right ≤ (before.map Run.right).toFinset.sup id :=
      Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_map_of_mem mem))
    exact Nat.lt_succ_of_le (le.trans (le_max_right _ _))
  have longer : last.finish < limit := Nat.lt_succ_of_le (le_max_left _ _)
  let stretch := last.withFinish limit
  have checkStretch : check (before ++ [stretch]) = true := by
    have facts := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1
    apply check_extend_finish facts.1 facts.2 (fun s sm => (highest s sm).le)
    · simpa only [heading,ite_true] using longer.le
    · simpa only [heading,ite_true] using covers
    · constructor
      · intro s mem a b gap constrained
        exact balance_of_check valid (List.mem_append_left _ mem) gap constrained
      · intro a b gap _ _
        exact balance_of_check valid (by simp) gap
  have startBefore : last.start < last.finish := of_decide_eq_true heading
  have stretchDir : stretch.forward = true :=
    decide_eq_true (startBefore.trans longer)
  have stretchRight : stretch.right = limit :=
    max_eq_right (startBefore.trans longer).le
  let added : Run := ⟨limit + 1,limit + 2 + rays.length,last.height,
    ascendingValleyMarks (limit + 2) rays⟩
  have addedWidth : added.start < added.finish := by dsimp [added]; omega
  have addedDir : added.forward = true := decide_eq_true addedWidth
  have addedLeft : added.left = limit + 1 := min_eq_left addedWidth.le
  obtain ⟨readMarks,sorted,markBounds⟩ := ascendingValleyMarks_data (limit + 2) rays
  have ordered : added.wellOrdered = true := by
    apply wellOrdered_of_pairwise_points
    simp only [addedDir,ite_true,Run.points]
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_cons.mpr ⟨?_,List.pairwise_map.mpr sorted⟩,by simp,?_⟩
    · intro x hx
      obtain ⟨m,mem,rfl⟩ := List.mem_map.mp hx
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (markBounds m mem).1
    · intro x hx y hy
      obtain rfl := List.mem_singleton.mp hy
      rcases List.mem_cons.mp hx with rfl | mark
      · exact addedWidth
      · obtain ⟨m,mem,rfl⟩ := List.mem_map.mp mark
        exact (markBounds m mem).2
  have validSingle : RunConditions [added] := by
    rw [RunConditions.iff_checks_against_lower]
    refine ⟨by simp,?_⟩
    intro s hs
    obtain rfl := List.mem_singleton.mp hs
    rw [show belowHeight [added] added.height = [] by simp [belowHeight]]
    exact ⟨ordered,by simp,fun _ _ _ _ => by simp [visibleBalance]⟩
  have path : RunConnections [added] := by
    refine ⟨?_,by simp,?_⟩
    · simp [stationAbscissas,addedWidth.ne]
    · intro s sm m mm
      obtain rfl := List.mem_singleton.mp sm
      have bounds := markBounds m mm
      have lo : added.start < m.1 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) bounds.1
      have hi : m.1 < added.finish := bounds.2
      simp [stationAbscissas,lo.ne.symm,hi.ne]
  have checked := check_splice_at_extremes (after := []) checkStretch validSingle path
    (stretchDir.trans addedDir.symm) rfl
    (by simpa only [stretchDir,ite_true,stretchRight,addedLeft] using Nat.lt_succ_self limit)
    (by intro s sm; simpa only [stretchDir,ite_true,stretchRight] using (covers s sm).le)
    (fun _ mem => (List.not_mem_nil mem).elim)
    (fun _ _ _ mem => (List.not_mem_nil mem).elim)
  refine ⟨stretch.splice added, checked, ?_, ?_, ?_, highest, ?_⟩
  · rw [show [stretch.splice added] = stretch.splice added :: [] from rfl,
      word_splice before [] (a := stretch) (b := added) rfl, word_extend_finish]
    have letters : word [added] = valleyLabels rays := by
      simpa only [word,List.append_nil,added,valleyLabels,List.map_map,Function.comp_def] using
        congrArg (List.map (fun r => if r = Ray.north then Junction.north else .south)) readMarks
    rw [letters]
  · have out : last.start < added.finish := startBefore.trans (longer.trans (by dsimp [added]; omega))
    exact (min_eq_left out.le).trans (min_eq_left startBefore.le).symm
  · change decide (last.start < added.finish) = true
    exact decide_eq_true (startBefore.trans (longer.trans (by dsimp [added]; omega)))
  · intro s mem
    change s.right < added.finish
    exact (covers s mem).trans (by dsimp [added]; omega)

private theorem filter_valleyLabels_turns (rays : List RayMatching.Ray) :
    (valleyLabels rays).filter (fun j => !j.switchWalls) = [] := by
  induction rays with
  | nil => rfl
  | cons r rs ih => cases r <;> simpa [valleyLabels,Junction.switchWalls] using ih

private theorem filter_diagram_marks_turns (marks : List RayMatching.Mark) :
    (marks.map (fun (_, mark) => if mark = RayMatching.Ray.north then
      Junction.north else .south)).filter (fun j => !j.switchWalls) = [] := by
  induction marks with
  | nil => rfl
  | cons m rest ih =>
    obtain ⟨x,r⟩ := m
    cases r <;> simpa [Junction.switchWalls] using ih

open RayDiagram in
private theorem diagram_word_turns_cons (a b : Run) (rest : List Run) :
    (word (a :: b :: rest)).filter (fun j => !j.switchWalls) =
      (if a.height > b.height then Junction.east else .west) ::
        (word (b :: rest)).filter (fun j => !j.switchWalls) := by
  change ((a.marks.map (fun m : RayMatching.Mark => if m.2 = RayMatching.Ray.north then
    Junction.north else .south)) ++ [if a.height > b.height then Junction.east else .west] ++
      word (b :: rest)).filter _ = _
  simp only [List.filter_append,filter_diagram_marks_turns,List.nil_append]
  by_cases lower : a.height > b.height <;> simp [lower,Junction.switchWalls]

open RayDiagram in
/-- Reading a ray diagram places one turn between each pair of successive runs. -/
theorem diagram_word_turn_count (runs : List Run) :
    ((word runs).filter (fun j => !j.switchWalls)).length = runs.length - 1 := by
  induction runs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => simp [word,filter_diagram_marks_turns]
    | cons b rest =>
      rw [diagram_word_turns_cons,List.length_cons,ih]
      simp

open RayDiagram RayMatching in
/-- In a drawing with two west turns the last run heads right and lies
above both earlier runs. Rays added to it can stay beyond all earlier
spans and retain an extreme initial endpoint. -/
private theorem append_rays_to_two_ascents {first : Run} {tail : List Run}
    (valid : check (first :: tail) = true)
    (turns : (word (first :: tail)).filter (fun j => !j.switchWalls) = [Junction.west,Junction.west])
    (start : ∀ s ∈ tail, if first.forward then first.start < s.left else s.right < first.start)
    (rays : List Ray) :
    ∃ (after : List Run), check (first :: after) = true ∧
      word (first :: after) = word (first :: tail) ++ valleyLabels rays ∧
      (∀ s ∈ after, first.start < s.left) ∧
      ∃ (pre : List Run) (ending : Run), first :: after = pre ++ [ending] ∧ ending.forward = true ∧
        (∀ s ∈ pre, s.height < ending.height) ∧ (∀ s ∈ pre, s.right < ending.finish) := by
  have size : tail.length = 2 := by
    simpa only [turns,List.length_cons,List.length_nil,Nat.add_sub_cancel] using
      (diagram_word_turn_count (first :: tail)).symm
  obtain ⟨middle,last,rfl⟩ : ∃ middle last, tail = [middle,last] := by
    cases tail with
    | nil => simp at size
    | cons a rest =>
      cases rest with
      | nil => simp at size
      | cons b rest =>
        have empty : rest = [] := List.length_eq_zero_iff.mp (by simpa using size)
        exact ⟨a,b,by rw [empty]⟩
  have upward :
      ¬ first.height > middle.height ∧ ¬ middle.height > last.height := by
    rw [diagram_word_turns_cons,diagram_word_turns_cons] at turns
    constructor
    · intro down
      simp [down] at turns
    · intro down
      simp [down] at turns
  have distinct := (RunConditions.of_check valid).heights
  simp only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,List.not_mem_nil,
    or_false,not_or,List.nodup_nil,and_true] at distinct
  have middleHigh : middle.height < last.height := lt_of_le_of_ne (Nat.le_of_not_gt upward.2) distinct.2.1
  have firstHigh : first.height < last.height := (Nat.le_of_not_gt upward.1).trans_lt middleHigh
  have firstDir : first.forward = true := by
    have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
    simp only [simpleCenterline,Bool.and_eq_true,List.head?_cons,Option.map_some,Option.getD_some] at simple
    exact simple.1.1.1.1.1.2
  have path := RunConnections.of_check valid
  have join₁ := path.connectors first middle (by simp)
  have join₂ := path.connectors middle last (by simp)
  simp only [joins,Bool.and_eq_true] at join₁ join₂
  have middleDir : middle.forward = false := by
    cases h : middle.forward <;> simp_all
  have lastDir : last.forward = true := by
    cases h : last.forward <;> simp_all
  have high (s : Run) (mem : s ∈ [first,middle]) : s.height < last.height := by
    rcases List.mem_pair.mp mem with rfl | rfl
    · exact firstHigh
    · exact middleHigh
  obtain ⟨ending, checked, read, edge, finalDir, finalHigh, finalExtreme⟩ :=
    append_rays_to_highest_forward_run (before := [first,middle]) valid high lastDir rays
  refine ⟨[middle, ending], checked, read, ?_, [first, middle], ending, rfl, finalDir, finalHigh, finalExtreme⟩
  intro s mem
  rcases List.mem_pair.mp mem with rfl | rfl
  · simpa only [firstDir, ite_true] using start s (by simp)
  · simpa only [firstDir, ite_true, edge] using start last (by simp)

open RayDiagram RayMatching in
private theorem two_east_reversed_extreme_start_and_highest_finish
    (left middle right : List Ray) (marked : middle ≠ []) :
    let suffix := valleyLabels middle ++ [Junction.east] ++ valleyLabels right
    let w := (valleyLabels left ++ [Junction.east]) ++ (valleyLabels middle ++ [Junction.east] ++ valleyLabels right)
    (∃ (first : Bool) (layout : TunnelWallOrder first suffix.get), layout.TerminalPageExposed) →
    ∃ (pre : List RayDiagram.Run) (ending : RayDiagram.Run), check (pre ++ [ending]) = true ∧ word (pre ++ [ending]) = reverseWord w ∧
      ending.forward = true ∧ (∀ s ∈ pre, s.height < ending.height) ∧
      (∀ s ∈ pre, s.right < ending.finish) ∧
      ∃ (head : Run) (tail : List Run), pre ++ [ending] = head :: tail ∧ ∀ s ∈ tail, head.start < s.left := by
  intro suffix w exposed
  obtain ⟨phase,order,free⟩ := exposed
  obtain ⟨before,last,checked,read,weak⟩ :=
    one_east_extreme_finish_of_terminal_exposure phase middle right marked ⟨order,free⟩
  obtain ⟨head,tail,revChecked,revRead,extreme⟩ := exists_check_reverseWord_of_extreme_finish
    checked (extreme_finish_strict_of_check checked weak)
  obtain ⟨first,rest,valid,turned,start⟩ := exists_check_append_turn_of_extreme_start revChecked false extreme
  have labels (rays : List Ray) : reverseWord (valleyLabels rays) =
      valleyLabels rays.reverse := reverseWord_ray_labels rays
  have turn : reverseWord [Junction.east] = [Junction.west] := rfl
  change word (first :: rest) = word (head :: tail) ++ [Junction.west] at turned
  have twoAscents : (word (first :: rest)).filter (fun j => !j.switchWalls) = [Junction.west,Junction.west] := by
    rw [turned,revRead,read]
    simp only [reverseWord_append,labels,turn,List.filter_append,filter_valleyLabels_turns,List.nil_append]
    rfl
  obtain ⟨after, extended, extRead, separated, pre, ending, atEnd, endDir, endHigh, endExtreme⟩ :=
    append_rays_to_two_ascents valid twoAscents start left.reverse
  have backwards : word (first :: after) = reverseWord w := by
    rw [extRead,turned,revRead,read]
    simp only [w,reverseWord_append,labels,turn,List.append_assoc]
  exact ⟨pre, ending, atEnd ▸ extended, atEnd ▸ backwards, endDir, endHigh, endExtreme,
    first, after, atEnd.symm, separated⟩

open RayDiagram RayMatching in
/-- A double descent can join two extreme finishes when its
one-east suffix has terminal exposure. -/
theorem double_descent_hasExtremeBridge (left middle right : List Ray) (marked : middle ≠ [])
    (exposed : ∃ (first : Bool)
      (layout : TunnelWallOrder first (valleyLabels middle ++ [Junction.east] ++ valleyLabels right).get),
      layout.TerminalPageExposed) :
    HasExtremeBridge ((valleyLabels left ++ [Junction.east]) ++ (valleyLabels middle ++ [Junction.east] ++ valleyLabels right)) := by
  obtain ⟨pre, ending, checked, read, forward, _, finish, head, tail, eq, start⟩ :=
    two_east_reversed_extreme_start_and_highest_finish left middle right marked exposed
  exact ⟨head, ending, tail, pre, eq.symm, eq ▸ checked, eq ▸ read, forward, start, finish⟩

open RayDiagram RayMatching in
theorem double_descent_hasExtremeBridge_of_match (left middle right : List Ray) (marked : middle ≠ [])
    {net : Int} (fit : Arrangable 0 net middle.reverse right) :
    HasExtremeBridge ((valleyLabels left ++ [Junction.east]) ++ (valleyLabels middle ++ [Junction.east] ++ valleyLabels right)) := by
  apply double_descent_hasExtremeBridge left middle right marked
  apply (terminalExposure_append_west_iff _).mp
  exact ⟨false, terminalExposure_of_matched_valley_at_west marked fit⟩

open RayDiagram RayMatching in
/-- An exposed double descent has an extreme finish. In reverse, the
one-east suffix gives an extreme start. The additional west turn and
the remaining rays extend the drawing on its right. -/
theorem two_east_extreme_finish_of_terminal_exposure
    (left middle right : List Ray) (marked : middle ≠ []) :
    let w := (valleyLabels left ++ [Junction.east]) ++ (valleyLabels middle ++ [Junction.east] ++ valleyLabels right)
    (∃ (first : Bool) (layout : TunnelWallOrder first w.get), layout.TerminalPageExposed) →
    ∃ (pre : List Run) (last : Run),
      check (pre ++ [last]) = true ∧ word (pre ++ [last]) = w ∧
        ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left := by
  intro w exposed
  obtain ⟨pre, ending, checked, read, _, _, _, head, tail, atStart, separated⟩ :=
    two_east_reversed_extreme_start_and_highest_finish left middle right marked
      (terminalExposure_of_suffix (u := valleyLabels left ++ [Junction.east])
        (v := valleyLabels middle ++ [Junction.east] ++ valleyLabels right) exposed)
  rw [atStart] at checked read
  have heading : head.forward = true := by
    have simple := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
    simp only [simpleCenterline, Bool.and_eq_true, List.head?_cons, Option.map_some, Option.getD_some] at simple
    exact simple.1.1.1.1.1.2
  obtain ⟨pre, ending, good, reads, outside⟩ := exists_check_reverseWord_of_extreme_start
    (RunConnections.of_check checked) (RunConditions.of_check checked)
    (by simpa only [heading, ite_true] using separated)
  rw [read, reverseWord_reverseWord] at reads
  exact ⟨pre, ending, good, reads, outside⟩

private theorem ray_match_length_le {a b : Int} {top bottom : List RayMatching.Ray}
    (fit : RayMatching.Arrangable a b top bottom) : top.length ≤ bottom.length := by
  induction fit with
  | done => simp
  | matchRay _ _ ih => simp only [List.length_cons,List.length_append]; omega

private theorem peak_nested_match_of_terminal_exposure (first : Bool)
    (left middle right : List RayMatching.Ray) (starts : left ≠ []) :
    let w := valleyLabels left ++ [Junction.west] ++ valleyLabels middle ++ [Junction.east] ++ valleyLabels right
    (∃ layout : TunnelWallOrder first w.get, layout.TerminalPageExposed) →
    ∃ pre under beyond : List RayMatching.Ray,
      right.reverse = pre ++ (under ++ beyond) ∧
      RayMatching.Arrangable 0 0 left.reverse under ∧
      RayMatching.Arrangable 0 0 middle (left.reverse ++ beyond) := by
  intro w exposed
  obtain ⟨layout,free⟩ := exposed
  let long := List.replicate (right.length + 1) RayMatching.Ray.north
  have marked : long.reverse ≠ [] := by simp [long]
  have leftMarked : left.reverse ≠ [] := by simpa using starts
  have labels (rays : List RayMatching.Ray) :
      reverseWord (valleyLabels rays) = valleyLabels rays.reverse := reverseWord_ray_labels rays
  have eastTurn : reverseWord [Junction.east] = [Junction.west] := rfl
  have westTurn : reverseWord [Junction.west] = [Junction.east] := rfl
  have noEast : .east ∉ Junction.west :: valleyLabels long := by
    rintro mem
    rcases List.mem_cons.mp mem with eq | mem
    · cases eq
    · exact no_east_in_reverseWord (no_west_in_ray_labels long.reverse)
        (by rwa [labels,List.reverse_reverse])
  have extended := layout.flatFoldable_append_no_east_of_terminal_page free noEast
  have reverse := (flatFoldable_iff_reverseWord first (w ++ Junction.west :: valleyLabels long)).mp extended
  have backwards : reverseWord (w ++ Junction.west :: valleyLabels long) =
      valleyLabels long.reverse ++ [Junction.east] ++ valleyLabels right.reverse ++ [Junction.west] ++
        valleyLabels middle.reverse ++ [Junction.east] ++ valleyLabels left.reverse := by
    rw [show Junction.west :: valleyLabels long = [Junction.west] ++ valleyLabels long from rfl]
    simp only [w,reverseWord_append,labels,List.append_assoc,eastTurn,westTurn]
  rw [backwards] at reverse
  rcases three_turn_rays_matches_of_flatFoldable first _ _ _ _ marked leftMarked reverse with
    ⟨_,outer⟩ | ⟨pre,under,beyond,parts,fitLast,fitAscent⟩
  · have limit := ray_match_length_le outer
    simp only [List.length_reverse,long,List.length_replicate] at limit
    omega
  exact ⟨pre,under,beyond,parts,fitLast,by simpa only [List.reverse_reverse] using fitAscent⟩

/-- A terminally exposed peak admits a checked diagram with an extreme finish. -/
theorem peak_extreme_finish_of_terminal_exposure (first : Bool)
    (left middle right : List RayMatching.Ray) (starts : left ≠ []) :
    let w := valleyLabels left ++ [Junction.west] ++ valleyLabels middle ++ [Junction.east] ++ valleyLabels right
    (∃ layout : TunnelWallOrder first w.get, layout.TerminalPageExposed) →
    ∃ (pre : List RayDiagram.Run) (last : RayDiagram.Run),
      RayDiagram.check (pre ++ [last]) = true ∧ RayDiagram.word (pre ++ [last]) = w ∧
        ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left := by
  intro w exposed
  obtain ⟨pre,under,beyond,parts,fitLast,fitAscent⟩ :=
    peak_nested_match_of_terminal_exposure first left middle right starts exposed
  have labels (rays : List RayMatching.Ray) :
      reverseWord (valleyLabels rays) = valleyLabels rays.reverse := reverseWord_ray_labels rays
  have eastTurn : reverseWord [Junction.east] = [Junction.west] := rfl
  have westTurn : reverseWord [Junction.west] = [Junction.east] := rfl
  obtain ⟨floor,foot,entry,far,up,low,checked,read,_,floorFoot,footEntry,entryFar⟩ :=
    RayDiagram.exists_positioned_three_turn_rays_of_nested_match [] pre under beyond
      middle.reverse left.reverse fitLast (by simpa only [List.reverse_reverse] using fitAscent)
  let cap : RayDiagram.Run := ⟨0,far,3,[]⟩
  let head : RayDiagram.Run := ⟨far,floor,0,RayDiagram.floorMarks floor (pre ++ (under ++ beyond))⟩
  let tail : List RayDiagram.Run := [⟨floor,entry,2,up⟩,⟨entry,foot,1,low⟩]
  change RayDiagram.check (cap :: head :: tail) = true at checked
  change RayDiagram.word (cap :: head :: tail) = _ at read
  have allTop (r : RayDiagram.Run) (mem : r ∈ head :: tail) : r.height < cap.height := by
    simp only [tail,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;> simp [cap,head]
  have perm : (cap :: head :: tail).Perm ((head :: tail) ++ [cap]) :=
    List.perm_append_comm (l₁ := [cap]) (l₂ := head :: tail)
  have conditions : RayDiagram.RunConditions (head :: tail) := by
    apply ((RayDiagram.RunConditions.of_check checked).perm perm).prefix_of_no_lower_overlap
    intro r mem s last below
    obtain rfl := List.mem_singleton.mp last
    exact ((allTop r mem).not_gt below).elim
  have wordTail : RayDiagram.word (head :: tail) = reverseWord w := by
    have short : RayDiagram.word (cap :: head :: tail) =
        Junction.east :: RayDiagram.word (head :: tail) := rfl
    have target : reverseWord w = valleyLabels right.reverse ++ [Junction.west] ++
        valleyLabels middle.reverse ++ [Junction.east] ++ valleyLabels left.reverse := by
      simp only [w,reverseWord_append,labels,List.append_assoc,eastTurn,westTurn]
    rw [target,parts]
    simpa only [short,show valleyLabels [] = [] from rfl,List.nil_append,List.append_assoc,
      List.cons_append,List.cons.injEq,true_and] using read
  have extreme (s : RayDiagram.Run) (mem : s ∈ tail) :
      if head.forward then head.start < s.left else s.right < head.start := by
    have heading : head.forward = false := by
      change decide (far < floor) = false
      exact decide_eq_false (by omega)
    simp only [tail,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;>
      simp only [heading,Bool.false_eq_true,ite_false,head,RayDiagram.Run.right] <;> omega
  obtain ⟨pre,last,valid,tag,outside⟩ := RayDiagram.exists_check_reverseWord_of_extreme_start
    (RayDiagram.RunConnections.of_check checked).tail conditions extreme
  rw [wordTail,reverseWord_reverseWord] at tag
  exact ⟨pre,last,valid,tag,outside⟩

/-- Terminal exposure of a west-east-west word forces a nested match
in reverse. A sufficiently long ray extension eliminates the outer
match, and the nested placement starts strictly beyond the other runs. -/
theorem west_east_west_extreme_finish_of_terminal_exposure (first : Bool)
    (left ascent floor right : List RayMatching.Ray) (starts : left ≠ []) :
    let w := valleyLabels left ++ [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++
      valleyLabels floor ++ [Junction.west] ++ valleyLabels right
    (∃ layout : TunnelWallOrder first w.get, layout.TerminalPageExposed) →
    ∃ (pre : List RayDiagram.Run) (last : RayDiagram.Run),
      RayDiagram.check (pre ++ [last]) = true ∧ RayDiagram.word (pre ++ [last]) = w ∧
        ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left := by
  intro w exposed
  obtain ⟨layout,free⟩ := exposed
  let long := List.replicate (floor.length + 1) RayMatching.Ray.north
  have leftMarked : (right ++ long).reverse ≠ [] := by simp [long]
  have rightMarked : left.reverse ≠ [] := by simpa using starts
  have reverseLabels (rs : List RayMatching.Ray) :
      reverseWord (valleyLabels rs) = valleyLabels rs.reverse := reverseWord_ray_labels rs
  have clear : .east ∉ valleyLabels long := by
    intro mem
    exact no_east_in_reverseWord (no_west_in_ray_labels long.reverse)
      (by rwa [reverseLabels,List.reverse_reverse])
  have extended := layout.flatFoldable_append_no_east_of_terminal_page free clear
  have reflected := (flatFoldable_iff_reverseWord first (w ++ valleyLabels long)).mp extended
  have eastTurn : reverseWord [Junction.east] = [Junction.west] := rfl
  have westTurn : reverseWord [Junction.west] = [Junction.east] := rfl
  have backwards : reverseWord w = valleyLabels right.reverse ++ [Junction.east] ++
      valleyLabels floor.reverse ++ [Junction.west] ++ valleyLabels ascent.reverse ++ [Junction.east] ++
      valleyLabels left.reverse := by
    simp only [w,reverseWord_append,reverseLabels,eastTurn,westTurn,List.append_assoc]
  have longer : reverseWord (w ++ valleyLabels long) = valleyLabels (right ++ long).reverse ++
      [Junction.east] ++ valleyLabels floor.reverse ++ [Junction.west] ++ valleyLabels ascent.reverse ++ [Junction.east] ++
      valleyLabels left.reverse := by
    rw [reverseWord_append,reverseLabels,backwards,List.reverse_append]
    simp only [valleyLabels,List.map_append,List.append_assoc]
  rw [longer] at reflected
  rcases three_turn_rays_matches_of_flatFoldable first _ _ _ _ leftMarked rightMarked reflected with
    ⟨_,outer⟩ | ⟨pre,under,beyond,parts,fitLast,fitAscent⟩
  · have limit := ray_match_length_le outer
    simp only [List.reverse_reverse,List.length_reverse,List.length_append,long,List.length_replicate] at limit
    omega
  obtain ⟨base,foot,entry,far,up,low,checked,read,positive,baseFoot,footEntry,entryFar⟩ :=
    RayDiagram.exists_positioned_three_turn_rays_of_nested_match right.reverse pre under beyond
      ascent.reverse left.reverse fitLast fitAscent
  let head : RayDiagram.Run := ⟨0,far,3,ascendingValleyMarks 1 right.reverse⟩
  let tail : List RayDiagram.Run := [⟨far,base,0,RayDiagram.floorMarks base (pre ++ (under ++ beyond))⟩,
    ⟨base,entry,2,up⟩,⟨entry,foot,1,low⟩]
  change RayDiagram.check (head :: tail) = true at checked
  change RayDiagram.word (head :: tail) = _ at read
  have extreme (s : RayDiagram.Run) (mem : s ∈ tail) :
      if head.forward then head.start < s.left else s.right < head.start := by
    have heading : head.forward = true := by
      change decide (0 < far) = true
      exact decide_eq_true (by omega)
    simp only [tail,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl <;>
      simp only [heading,ite_true,head,RayDiagram.Run.left] <;> omega
  obtain ⟨before,last,valid,tag,outside⟩ := RayDiagram.exists_check_reverseWord_of_extreme_start
    (RayDiagram.RunConnections.of_check checked) (RayDiagram.RunConditions.of_check checked) extreme
  have reads : RayDiagram.word (head :: tail) = reverseWord w := by
    rw [backwards,parts]
    exact read
  rw [reads,reverseWord_reverseWord] at tag
  exact ⟨before,last,valid,tag,outside⟩

/-- Terminal exposure forces the opening projection in the original
wall order. The auxiliary ray extension only rules out the other route. -/
theorem east_west_east_opening_projects_of_terminal_exposure (first : Bool)
    (left middle ascent right : List RayMatching.Ray) (marked : 0 < ascent.length) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
      valleyLabels ascent ++ [Junction.east] ++ valleyLabels right
    ∀ layout : TunnelWallOrder first w.get, layout.TerminalPageExposed →
      ∃ (a : JunctionInterval w.length left.length) (b : JunctionInterval w.length middle.length),
        a.start = 0 ∧ b.start = left.length + 1 ∧ a.ReachesFarEnd b layout := by
  intro w layout free
  let extra := List.replicate (middle.length + 1) RayMatching.Ray.north
  let suffix := valleyLabels extra
  have noEast : .east ∉ suffix := by
    intro mem
    have read : reverseWord (valleyLabels extra.reverse) = suffix := by
      have rev : reverseWord (valleyLabels extra.reverse) = valleyLabels extra.reverse.reverse :=
        reverseWord_ray_labels extra.reverse
      simpa only [List.reverse_reverse] using rev
    exact no_east_in_reverseWord (no_west_in_ray_labels extra.reverse) (read.symm ▸ mem)
  obtain ⟨phase, extended, compares⟩ := layout.extend_preserving free noEast
  have shape : w ++ suffix = valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
      valleyLabels ascent ++ [Junction.east] ++ valleyLabels (right ++ extra) := by
    simp [w, suffix, valleyLabels, List.map_append, List.append_assoc]
  have rightMarked : right ++ extra ≠ [] := by simp [extra]
  rcases three_turn_rays_projection_or_nested_match (trailing := []) extended left middle ascent
    (right ++ extra) (by simpa only [List.append_nil] using shape) marked rightMarked with ⟨⟨outer, floor, outerStart, floorStart, route⟩, _⟩ |
      ⟨_, before, under, beyond, pieces, matchRight, _⟩
  · let interval : JunctionInterval (w ++ suffix).length w.length := ⟨0, by simp⟩
    let a : JunctionInterval w.length left.length := ⟨0, by simp [w, valleyLabels]⟩
    let b : JunctionInterval w.length middle.length := ⟨left.length + 1, by
      simp only [w, valleyLabels, List.length_append, List.length_map, List.length_cons, List.length_nil]
      omega⟩
    have sameA : outer = a.shiftedInto interval := by
      cases outer
      exact (JunctionInterval.mk.injEq _ _ _ _).mpr outerStart
    have sameB : floor = b.shiftedInto interval := by
      cases floor
      apply (JunctionInterval.mk.injEq _ _ _ _).mpr
      simpa [interval, b] using floorStart
    rw [sameA, sameB] at route
    obtain ⟨k, within, track, starts, reaches⟩ := route
    change (a.shiftedInto interval).RayProjection ((b.takePrefix k within).shiftedInto interval) extended at track
    exact ⟨a, b, rfl, rfl, k, within, JunctionInterval.RayProjection.of_shift a interval compares track, starts, reaches⟩
  · have enough := ray_match_length_le matchRight
    have size := congrArg List.length pieces
    simp only [List.length_append, extra, List.length_replicate] at enough size
    omega

/-- In a terminally exposed east-west-east stack, the middle ascent
hosts the entire first descent. Its near end hosts the last descent gap. -/
theorem east_west_east_ascent_hosts_descent_of_terminal_exposure (first : Bool)
    (left middle ascent right : List RayMatching.Ray) (marked : 0 < ascent.length)
    (hasMiddle : middle ≠ []) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
      valleyLabels ascent ++ [Junction.east] ++ valleyLabels right
    ∀ layout : TunnelWallOrder first w.get, layout.TerminalPageExposed →
      ∃ (c : JunctionInterval w.length ascent.length) (b : JunctionInterval w.length middle.length),
        c.start = left.length + middle.length + 2 ∧ b.start = left.length + 1 ∧
        ∃ route : c.RayProjection b layout, route.host (Fin.last middle.length) = 0 := by
  intro w layout free
  let extra := List.replicate (right.length + 1) RayMatching.Ray.north
  let suffix := Junction.west :: valleyLabels extra
  have noEast : .east ∉ suffix := by
    intro mem
    rcases List.mem_cons.mp mem with eq | mem
    · cases eq
    have read : reverseWord (valleyLabels extra.reverse) = valleyLabels extra := by
      have rev : reverseWord (valleyLabels extra.reverse) = valleyLabels extra.reverse.reverse :=
        reverseWord_ray_labels extra.reverse
      simpa only [List.reverse_reverse] using rev
    exact no_east_in_reverseWord (no_west_in_ray_labels extra.reverse) (read.symm ▸ mem)
  obtain ⟨phase, extended, _, compares⟩ := layout.reverse_extension_preserving free noEast
  have rayLabels (rays : List RayMatching.Ray) :
      reverseWord (valleyLabels rays) = valleyLabels rays.reverse := reverseWord_ray_labels rays
  have east : reverseWord [Junction.east] = [Junction.west] := rfl
  have west : reverseWord [Junction.west] = [Junction.east] := rfl
  have front : reverseWord suffix = valleyLabels extra.reverse ++ [Junction.east] := by
    rw [show suffix = [Junction.west] ++ valleyLabels extra from rfl, reverseWord_append, rayLabels, west]
  have shape : reverseWord suffix ++ reverseWord w =
      valleyLabels extra.reverse ++ [Junction.east] ++ valleyLabels right.reverse ++ [Junction.west] ++
        valleyLabels ascent.reverse ++ [Junction.east] ++ (valleyLabels middle.reverse ++
          ([Junction.west] ++ valleyLabels left.reverse)) := by
    simp only [front, w, reverseWord_append, rayLabels, east, west, List.append_assoc]
  rcases three_turn_rays_projection_or_nested_match extended extra.reverse right.reverse
    ascent.reverse middle.reverse shape (by simpa using marked) (by simpa using hasMiddle) with
    ⟨_, net, opening⟩ | ⟨⟨high, low, highStart, lowStart, nested, near⟩, _⟩
  · have limit := ray_match_length_le opening
    simp only [List.reverse_reverse, List.length_reverse, extra, List.length_replicate] at limit
    omega
  · let interval : JunctionInterval (reverseWord suffix ++ reverseWord w).length w.length :=
      ⟨(reverseWord suffix).length, by simp⟩
    let c : JunctionInterval w.length ascent.length := ⟨left.length + middle.length + 2, by
      simp only [w, valleyLabels, List.length_append, List.length_map, List.length_cons, List.length_nil]
      omega⟩
    let b : JunctionInterval w.length middle.length := ⟨left.length + 1, by
      simp only [w, valleyLabels, List.length_append, List.length_map, List.length_cons, List.length_nil]
      omega⟩
    let cRev : JunctionInterval w.length ascent.reverse.length :=
      ⟨c.reversed.start, by simpa only [List.length_reverse] using c.reversed.fits⟩
    let bRev : JunctionInterval w.length middle.reverse.length :=
      ⟨b.reversed.start, by simpa only [List.length_reverse] using b.reversed.fits⟩
    have highAt : high = cRev.shiftedInto interval := by
      cases high
      apply (JunctionInterval.mk.injEq _ _ _ _).mpr
      simp only [interval, reverseWord_length, cRev,
        JunctionInterval.reversed, c, suffix, valleyLabels, List.length_cons, List.length_map,
        w, List.length_append, List.length_nil]
      simp only [List.length_reverse] at highStart
      omega
    have lowAt : low = bRev.shiftedInto interval := by
      cases low
      apply (JunctionInterval.mk.injEq _ _ _ _).mpr
      simp only [interval, reverseWord_length, bRev,
        JunctionInterval.reversed, b, suffix, valleyLabels, List.length_cons, List.length_map,
        w, List.length_append, List.length_nil]
      simp only [List.length_reverse] at lowStart
      omega
    have agrees (p q : StackAssembly.Wall w.length) :
        (extended.wallRank (interval.wall p)).val < (extended.wallRank (interval.wall q)).val ↔
          (layout.reverse.wallRank p).val < (layout.reverse.wallRank q).val := by
      simpa only [Fin.rev_rev, TunnelWallOrder.reverse] using compares (p.1, p.2.rev) (q.1, q.2.rev)
    have pull {outer : JunctionInterval (reverseWord suffix ++ reverseWord w).length ascent.reverse.length}
        {inner : JunctionInterval (reverseWord suffix ++ reverseWord w).length middle.reverse.length}
        (outerEq : outer = cRev.shiftedInto interval) (innerEq : inner = bRev.shiftedInto interval)
        (route : outer.RayProjection inner extended) (starts : route.host 0 = Fin.last ascent.reverse.length) :
        ∃ original : cRev.RayProjection bRev layout.reverse, original.host 0 = Fin.last ascent.reverse.length := by
      subst outer
      subst inner
      exact ⟨JunctionInterval.RayProjection.of_shift cRev interval agrees route, starts⟩
    obtain ⟨original, starts⟩ := pull highAt lowAt nested near
    have restore {aLen bLen : Nat}
        (aEq : aLen = ascent.length) (bEq : bLen = middle.length)
        (above : JunctionInterval w.length aLen) (below : JunctionInterval w.length bLen)
        (aStart : above.start = c.reversed.start) (bStart : below.start = b.reversed.start)
        (route : above.RayProjection below layout.reverse)
        (near : route.host 0 = Fin.last aLen) :
        ∃ route : c.RayProjection b layout, route.host (Fin.last middle.length) = 0 := by
      subst aLen
      subst bLen
      have ha : above = c.reversed := by
        cases above
        exact (JunctionInterval.mk.injEq _ _ _ _).mpr aStart
      have hb : below = b.reversed := by
        cases below
        exact (JunctionInterval.mk.injEq _ _ _ _).mpr bStart
      subst above
      subst below
      exact ⟨route.unreverse, by
        change (route.host (Fin.last middle.length).rev).rev = _
        rw [Fin.rev_last, near, Fin.rev_last]⟩
    exact ⟨c, b, rfl, rfl, restore List.length_reverse List.length_reverse
      cRev bRev rfl rfl original starts⟩

/-- The host of the first descent at its opening turn contains the
outside of that turn in the original terminally exposed stack. -/
theorem east_west_east_ascent_hosts_opening_of_terminal_exposure (first : Bool)
    (left middle ascent right : List RayMatching.Ray) (marked : 0 < ascent.length) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
      valleyLabels ascent ++ [Junction.east] ++ valleyLabels right
    ∀ (layout : TunnelWallOrder first w.get), layout.TerminalPageExposed →
      ∀ (c : JunctionInterval w.length ascent.length) (b : JunctionInterval w.length middle.length),
        c.start = left.length + middle.length + 2 → b.start = left.length + 1 →
        ∀ route : c.RayProjection b layout, route.host (Fin.last middle.length) = 0 →
          c.ContainsGap layout (route.host 0) ⟨left.length, by simp [w, valleyLabels]⟩ := by
  intro w layout free c b cStart bStart route ends
  let extra := List.replicate (middle.length + 1) RayMatching.Ray.north
  let suffix := valleyLabels extra
  have noEast : .east ∉ suffix := by
    intro mem
    have read : reverseWord (valleyLabels extra.reverse) = valleyLabels extra.reverse.reverse :=
      reverseWord_ray_labels extra.reverse
    rw [List.reverse_reverse] at read
    exact no_east_in_reverseWord (no_west_in_ray_labels extra.reverse) (read.symm ▸ mem)
  obtain ⟨phase, extended, compares⟩ := layout.extend_preserving free noEast
  let big := w ++ suffix
  let preB := valleyLabels left ++ [Junction.east]
  let preC := preB ++ valleyLabels middle ++ [Junction.west]
  let preD := preC ++ valleyLabels ascent ++ [Junction.east]
  obtain ⟨e, eAt, eKind⟩ := turn_at_append (w := big) (pre := valleyLabels left) (turn := .east)
    (post := valleyLabels middle ++ [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels (right ++ extra))
    (by simp [big, w, suffix, valleyLabels, List.append_assoc])
  obtain ⟨u, uAt, uKind⟩ := turn_at_append (w := big) (pre := preB ++ valleyLabels middle) (turn := .west)
    (post := valleyLabels ascent ++ [Junction.east] ++ valleyLabels (right ++ extra))
    (by simp [big, w, suffix, preB, valleyLabels, List.append_assoc])
  obtain ⟨v, vAt, vKind⟩ := turn_at_append (w := big) (pre := preC ++ valleyLabels ascent) (turn := .east)
    (post := valleyLabels (right ++ extra))
    (by simp [big, w, suffix, preB, preC, valleyLabels, List.append_assoc])
  obtain ⟨b', bAt, readB⟩ := ray_interval_of_append (w := big) (pre := preB) (rays := middle)
    (post := [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels (right ++ extra))
    (by simp [big, w, suffix, preB, valleyLabels, List.append_assoc])
  obtain ⟨c', cAt, readC⟩ := ray_interval_of_append (w := big) (pre := preC) (rays := ascent)
    (post := [Junction.east] ++ valleyLabels (right ++ extra))
    (by simp [big, w, suffix, preB, preC, valleyLabels, List.append_assoc])
  obtain ⟨d', dAt, readD⟩ := ray_interval_of_append (w := big) (pre := preD) (rays := right ++ extra)
    (post := [])
    (by simp [big, w, suffix, preB, preC, preD, valleyLabels, List.append_assoc])
  let interval : JunctionInterval big.length w.length := ⟨0, by simp [big]⟩
  have movedB : b.shiftedInto interval = b' := by
    cases b'
    apply (JunctionInterval.mk.injEq _ _ _ _).mpr
    simpa only [interval, Nat.zero_add, bStart, preB, valleyLabels, List.length_append, List.length_map,
      List.length_cons, List.length_nil] using bAt.symm
  have movedC : c.shiftedInto interval = c' := by
    cases c'
    apply (JunctionInterval.mk.injEq _ _ _ _).mpr
    simp only [interval, Nat.zero_add, cStart]
    simp only [preC, preB, valleyLabels, List.length_append, List.length_map,
      List.length_cons, List.length_nil] at cAt
    omega
  have rays {rs : List RayMatching.Ray} {run : JunctionInterval big.length rs.length}
      (reads : ∀ j, big.get (run.junction j) = (rs.get j).junction) (j : Fin rs.length) :
      (big.get (run.junction j)).switchWalls = true := by
    rw [reads]
    cases rs.get j <;> rfl
  have long : middle.length < (right ++ extra).length := by simp [extra]; omega
  have bBeg : b'.start = e.val + 1 := by simp [bAt, eAt, preB, valleyLabels]
  have bEnd : b'.start + middle.length = u.val := by simp [bAt, uAt, valleyLabels]
  have cBeg : c'.start = u.val + 1 := by simp [cAt, uAt, preC, Nat.add_assoc]
  have cEnd : c'.start + ascent.length = v.val := by simp [cAt, vAt, valleyLabels]
  have dBeg : d'.start = v.val + 1 := by simp [dAt, vAt, preD, Nat.add_assoc]
  have eGap : interval.gap ⟨left.length, by simp [w, valleyLabels]⟩ = e.castSucc := by
    apply Fin.ext
    change 0 + left.length = e.val
    simpa only [Nat.zero_add, valleyLabels, List.length_map] using eAt.symm
  let shifted := JunctionInterval.RayProjection.to_shift c interval compares route
  have transfer {a₁ a₂ : JunctionInterval big.length ascent.length}
      {b₁ b₂ : JunctionInterval big.length middle.length}
      (aEq : a₁ = a₂) (bEq : b₁ = b₂) (proj : a₁.RayProjection b₁ extended) :
      ∃ ready : a₂.RayProjection b₂ extended, ready.host = proj.host := by
    subst a₂
    subst b₂
    exact ⟨proj, rfl⟩
  obtain ⟨ready, readyHosts⟩ := transfer movedC movedB shifted
  have held := JunctionInterval.ascent_hosts_opening_east_of_long_descent b' c' d' extended marked long
    (rays readB) (rays readC) (rays readD) eKind uKind vKind bBeg bEnd cBeg cEnd dBeg ready
    (by rw [readyHosts]; exact ends)
  rw [readyHosts] at held
  change c'.ContainsGap extended (route.host 0) e.castSucc at held
  rw [← movedC, ← eGap] at held
  simp only [JunctionInterval.ContainsGap, InsideTunnel, JunctionInterval.shiftedInto_gap, wallInterval] at held ⊢
  exact ⟨(compares (false, c.gap (route.host 0)) (false, _)).mp held.1,
    (compares (true, _) (true, c.gap (route.host 0))).mp held.2⟩

/-- Terminal exposure of an east-west-east word forces a match of its
opening ray run into the first descent. Extending the last descent beyond
the length of the first rules out the nested alternative. -/
theorem east_west_east_left_match_of_terminal_exposure (first : Bool)
    (left floor ascent right : List RayMatching.Ray) (starts : left ≠ []) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++
      valleyLabels ascent ++ [Junction.east] ++ valleyLabels right
    (∃ layout : TunnelWallOrder first w.get, layout.TerminalPageExposed) →
    ∃ net, RayMatching.Arrangable 0 net left.reverse floor := by
  intro w exposed
  obtain ⟨layout,free⟩ := exposed
  let long := List.replicate (floor.length + 1) RayMatching.Ray.north
  have marked : right ++ long ≠ [] := by simp [long]
  have clear : .east ∉ valleyLabels long := by
    intro mem
    obtain ⟨ray,_,kind⟩ := List.mem_map.mp mem
    cases ray <;> contradiction
  have extended := layout.flatFoldable_append_no_east_of_terminal_page free clear
  have read : w ++ valleyLabels long =
      valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++
        valleyLabels ascent ++ [Junction.east] ++ valleyLabels (right ++ long) := by
    simp [w,valleyLabels,List.append_assoc]
  rw [read] at extended
  rcases three_turn_rays_matches_of_flatFoldable first _ _ _ _ starts marked extended with
    leftMatch | ⟨before,under,beyond,parts,descends,_⟩
  · exact leftMatch
  · have limit := ray_match_length_le descends
    have size := congrArg List.length parts
    simp only [List.length_append,long,List.length_replicate] at limit size
    omega

/-- A terminally exposed east-west-east word can end at an extreme
when the middle ascent carries no rays. Exposure forces the opening
match and the nested matches in the peak suffix. -/
theorem east_west_east_unmarked_extreme_finish_of_terminal_exposure (first : Bool)
    (left middle right : List RayMatching.Ray) (starts : left ≠ []) (hasMiddle : middle ≠ []) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west,Junction.east] ++ valleyLabels right
    (∃ layout : TunnelWallOrder first w.get, layout.TerminalPageExposed) →
    ∃ (pre : List RayDiagram.Run) (last : RayDiagram.Run),
      RayDiagram.check (pre ++ [last]) = true ∧ RayDiagram.word (pre ++ [last]) = w ∧
        ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left := by
  intro w exposed
  let suffix := valleyLabels middle ++ [Junction.west] ++ valleyLabels [] ++ [Junction.east] ++ valleyLabels right
  have parts : w = (valleyLabels left ++ [Junction.east]) ++ suffix := by
    simp [w,suffix,valleyLabels,List.append_assoc]
  have noAscent : w = valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
      valleyLabels [] ++ [Junction.east] ++ valleyLabels right := by
    simp [w,valleyLabels,List.append_assoc]
  obtain ⟨v,leftFit⟩ := east_west_east_left_match_of_terminal_exposure first left middle [] right starts
    (noAscent ▸ exposed)
  obtain ⟨phase,suffixLayout,suffixFree⟩ := terminalExposure_of_suffix
    (u := valleyLabels left ++ [Junction.east]) (v := suffix) ⟨first, parts ▸ exposed⟩
  obtain ⟨before,under,beyond,split,nested,upper⟩ := peak_nested_match_of_terminal_exposure
    phase middle [] right hasMiddle ⟨suffixLayout,suffixFree⟩
  obtain ⟨pre,last,valid,read,extreme⟩ := RayDiagram.exists_extreme_finish_of_unmarked_ascent_matches
    left before under beyond middle.reverse starts (by simpa only [List.reverse_reverse] using leftFit)
    nested upper
  rw [← split,List.reverse_reverse,List.reverse_reverse] at read
  exact ⟨pre,last,valid,read,extreme⟩

/-- With the final descent matched, the opening and ascent matches
can share the first descent wherever the opening retains the ascent's rays. -/
theorem east_west_east_matches_of_aligned_opening
    {left middle ascent right beforeD underB beyondD : List RayMatching.Ray}
    (lastSplit : right.reverse = beforeD ++ (underB ++ beyondD))
    (nested : RayMatching.Arrangable 0 0 middle.reverse underB)
    (opening : Fin left.reverse.length ↪o Fin middle.length)
    (upper : Fin ascent.reverse.length ↪o Fin (beyondD.reverse ++ middle).length)
    (openingLabels : ∀ i, left.reverse.get i = middle.get (opening i))
    (upperLabels : ∀ i, ascent.reverse.get i = (beyondD.reverse ++ middle).get (upper i))
    (openingLevels : ∀ i, RayMatching.balance (left.reverse.take i.val) =
      RayMatching.balance (middle.take (opening i).val))
    (upperLevels : ∀ i, RayMatching.balance (ascent.reverse.take i.val) =
      RayMatching.balance ((beyondD.reverse ++ middle).take (upper i).val))
    (marked : 0 < left.reverse.length)
    (total : RayMatching.balance (beyondD.reverse ++ middle) = RayMatching.balance ascent.reverse)
    (aligned : ∀ i, beyondD.length ≤ (upper i).val →
      (upper i).val ≤ beyondD.length + (opening ⟨left.reverse.length - 1, by omega⟩).val →
      ∃ j, beyondD.length + (opening j).val = (upper i).val) :
    RayDiagram.EastWestEastMatches left middle ascent right := by
  obtain ⟨underA, beforeB, split, fitsOpening, fitsAscent⟩ :=
    RayMatching.arrangable_of_compressed_block opening upper openingLabels upperLabels
      openingLevels upperLevels marked total (by simpa only [List.length_reverse] using aligned)
  refine ⟨beforeB.reverse, underA.reverse, beforeD, underB, beyondD, ?_, lastSplit, ?_, nested, ?_⟩
  · simpa only [List.reverse_append] using congrArg List.reverse split
  · simpa only [List.reverse_reverse] using fitsOpening.reverse
  · simpa only [List.reverse_append, List.reverse_reverse, List.append_assoc] using fitsAscent.reverse

/-- When the opening arm is a suffix of the first descent in horizontal
order, inserting it leaves the ray word seen by the ascent unchanged. -/
theorem east_west_east_matches_of_terminal_exposure_of_opening_suffix (first : Bool)
    (left middle ascent right : List RayMatching.Ray) (hasMiddle : middle ≠ [])
    (opening : left <:+ middle.reverse) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
      valleyLabels ascent ++ [Junction.east] ++ valleyLabels right
    (∃ layout : TunnelWallOrder first w.get, layout.TerminalPageExposed) →
    RayDiagram.EastWestEastMatches left middle ascent right := by
  intro w exposed
  let suffix := valleyLabels middle ++ [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right
  have parts : w = (valleyLabels left ++ [Junction.east]) ++ suffix := by simp [w,suffix,List.append_assoc]
  obtain ⟨phase,layout,free⟩ := terminalExposure_of_suffix
    (u := valleyLabels left ++ [Junction.east]) (v := suffix) ⟨first,parts ▸ exposed⟩
  obtain ⟨before,under,beyond,split,nested,upper⟩ := peak_nested_match_of_terminal_exposure
    phase middle ascent right hasMiddle ⟨layout,free⟩
  obtain ⟨beforeB,readB⟩ := List.suffix_iff_exists_eq_append.mp opening
  have identical (rays : List RayMatching.Ray) : RayMatching.Arrangable 0 0 rays rays := by
    induction rays with
    | nil => exact .done rfl
    | cons ray rest ih => exact .matchRay (gap := []) rfl ih
  exact ⟨beforeB,left,before,under,beyond,readB,split,identical left,nested,by
    simpa only [readB] using upper⟩

private theorem ray_match_prefix_of_constant_lower {l r : Int}
    {upper lower : List RayMatching.Ray} (fit : RayMatching.Arrangable l r upper lower)
    (ray : RayMatching.Ray) (zero : l = 0) (uniform : ∀ j ∈ lower, j = ray) : upper <+: lower := by
  have uniformBalance (rays : List RayMatching.Ray) (same : ∀ j ∈ rays, j = ray) :
      RayMatching.balance rays = rays.length * ray.turn := by
    induction rays with
    | nil => simp [RayMatching.balance]
    | cons j tail ih =>
      have tag := same j List.mem_cons_self
      have rest := ih (fun r mem => same r (List.mem_cons_of_mem _ mem))
      simp only [RayMatching.balance,tag,List.length_cons,Nat.cast_add,Nat.cast_one,rest,Int.add_mul,Int.one_mul]
      omega
  induction fit with
  | done _ => exact List.nil_prefix
  | @matchRay l r x top gap rest lead fit ih =>
    have eq := uniformBalance gap (fun j mem => uniform j (List.mem_append_left _ mem))
    have empty : gap = [] := by
      apply List.length_eq_zero_iff.mp
      rw [lead,zero] at eq
      rcases mul_eq_zero.mp eq.symm with lengthZero | rayZero
      · exact_mod_cast lengthZero
      · cases ray <;> simp [RayMatching.Ray.turn] at rayZero
    subst gap
    have pre := ih rfl (fun j mem => uniform j (by simp [mem]))
    obtain ⟨tail,same⟩ := List.prefix_iff_exists_eq_append.mp pre
    exact List.prefix_iff_exists_eq_append.mpr ⟨tail,by simp [same]⟩

/-- A constant first descent forces the opening match to be a literal
suffix when read horizontally. Thus terminal exposure supplies all
three compatible matches, even if the middle ascent has rays. -/
theorem east_west_east_matches_of_terminal_exposure_of_constant_descent (first : Bool)
    (left middle ascent right : List RayMatching.Ray) (starts : left ≠ []) (hasMiddle : middle ≠ [])
    (ray : RayMatching.Ray) (uniform : ∀ j ∈ middle, j = ray) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
      valleyLabels ascent ++ [Junction.east] ++ valleyLabels right
    (∃ layout : TunnelWallOrder first w.get, layout.TerminalPageExposed) →
    RayDiagram.EastWestEastMatches left middle ascent right := by
  intro w exposed
  obtain ⟨_,fit⟩ := east_west_east_left_match_of_terminal_exposure first left middle ascent right starts exposed
  have initial := ray_match_prefix_of_constant_lower fit ray rfl uniform
  have suffix : left <:+ middle.reverse := by
    obtain ⟨rest,read⟩ := List.prefix_iff_exists_eq_append.mp initial
    exact List.suffix_iff_exists_eq_append.mpr ⟨rest.reverse,
      by simpa only [List.reverse_append,List.reverse_reverse] using congrArg List.reverse read⟩
  exact east_west_east_matches_of_terminal_exposure_of_opening_suffix first left middle ascent right
    hasMiddle suffix exposed

private theorem ray_match_prefix_of_nearly_equal_lengths {l r : Int}
    {upper lower : List RayMatching.Ray} (fit : RayMatching.Arrangable l r upper lower)
    (zero : l = 0) (near : lower.length ≤ upper.length + 1) : upper <+: lower := by
  induction fit with
  | done _ => exact List.nil_prefix
  | @matchRay l r x top gap rest lead fit ih =>
    have used := ray_match_length_le fit
    simp only [List.length_append,List.length_cons] at near
    have empty : gap = [] := by
      cases gap with
      | nil => rfl
      | cons ray tail =>
        have noTail : tail = [] := List.length_eq_zero_iff.mp (by
          simp only [List.length_cons] at near
          omega)
        subst tail
        rw [zero] at lead
        cases ray <;> simp [RayMatching.balance,RayMatching.Ray.turn] at lead
    subst gap
    have initial := ih rfl (by simp only [List.length_nil,Nat.zero_add] at near; omega)
    obtain ⟨tail,same⟩ := List.prefix_iff_exists_eq_append.mp initial
    exact List.prefix_iff_exists_eq_append.mpr ⟨tail,by simp [same]⟩

/-- With room for at most one unmatched ray, the opening match cannot
skip a nonempty balanced block. The opening rays are therefore a suffix
of the first descent in horizontal order. -/
theorem east_west_east_matches_of_terminal_exposure_of_nearly_equal_lengths (first : Bool)
    (left middle ascent right : List RayMatching.Ray) (starts : left ≠ []) (hasMiddle : middle ≠ [])
    (near : middle.length ≤ left.length + 1) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
      valleyLabels ascent ++ [Junction.east] ++ valleyLabels right
    (∃ layout : TunnelWallOrder first w.get, layout.TerminalPageExposed) →
    RayDiagram.EastWestEastMatches left middle ascent right := by
  intro w exposed
  obtain ⟨_,fit⟩ := east_west_east_left_match_of_terminal_exposure first left middle ascent right starts exposed
  have initial := ray_match_prefix_of_nearly_equal_lengths fit rfl (by simpa using near)
  obtain ⟨rest,read⟩ := List.prefix_iff_exists_eq_append.mp initial
  have suffix : left <:+ middle.reverse := List.suffix_iff_exists_eq_append.mpr ⟨rest.reverse,
    by simpa only [List.reverse_append,List.reverse_reverse] using congrArg List.reverse read⟩
  exact east_west_east_matches_of_terminal_exposure_of_opening_suffix first left middle ascent right
    hasMiddle suffix exposed

/-- A marked, terminally exposed east-west-east word supplies all three
matches required for an extreme finish. -/
theorem east_west_east_matches_of_terminal_exposure (first : Bool)
    (left middle ascent right : List RayMatching.Ray) (starts : left ≠ []) (hasMiddle : middle ≠ [])
    (marked : ascent ≠ []) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
      valleyLabels ascent ++ [Junction.east] ++ valleyLabels right
    (∃ layout : TunnelWallOrder first w.get, layout.TerminalPageExposed) →
      RayDiagram.EastWestEastMatches left middle ascent right := by
  intro w exposed
  obtain ⟨layout, free⟩ := exposed
  have ascentMarked := List.length_pos_of_ne_nil marked
  obtain ⟨c, b, cStart, bStart, high, highEnd⟩ :=
    east_west_east_ascent_hosts_descent_of_terminal_exposure first left middle ascent right
      ascentMarked hasMiddle layout free
  have originalInside := east_west_east_ascent_hosts_opening_of_terminal_exposure first left middle
    ascent right ascentMarked layout free c b cStart bStart high highEnd
  let extra := List.replicate (right.length + 1) RayMatching.Ray.north
  let suffix := Junction.west :: valleyLabels extra
  have noEast : .east ∉ suffix := by
    intro mem
    rcases List.mem_cons.mp mem with eq | mem
    · cases eq
    have read : reverseWord (valleyLabels extra.reverse) = valleyLabels extra.reverse.reverse :=
      reverseWord_ray_labels extra.reverse
    rw [List.reverse_reverse] at read
    exact no_east_in_reverseWord (no_west_in_ray_labels extra.reverse) (read.symm ▸ mem)
  obtain ⟨phase, extended, _, compares⟩ := layout.reverse_extension_preserving free noEast
  let big := reverseWord suffix ++ reverseWord w
  let interval : JunctionInterval big.length w.length := ⟨(reverseWord suffix).length, by simp [big]⟩
  let arms := valleyLabels extra.reverse ++ [Junction.east] ++ valleyLabels right.reverse ++ [Junction.west] ++
    valleyLabels ascent.reverse ++ [Junction.east] ++ valleyLabels middle.reverse
  have rayLabels (rays : List RayMatching.Ray) :
      reverseWord (valleyLabels rays) = valleyLabels rays.reverse := reverseWord_ray_labels rays
  have east : reverseWord [Junction.east] = [Junction.west] := rfl
  have west : reverseWord [Junction.west] = [Junction.east] := rfl
  have front : reverseWord suffix = valleyLabels extra.reverse ++ [Junction.east] := by
    rw [show suffix = [Junction.west] ++ valleyLabels extra from rfl, reverseWord_append, rayLabels, west]
  have shape : big = arms ++ ([Junction.west] ++ valleyLabels left.reverse) := by
    simp only [big, front, arms, w, reverseWord_append, rayLabels, east, west, List.append_assoc]
  obtain ⟨pos⟩ := three_turn_ray_positions extra.reverse right.reverse ascent.reverse middle.reverse
    (by simpa only [arms, List.append_assoc] using shape)
  rcases three_turn_projection_or_nested_crossings pos extended
    (by simpa only [List.length_reverse] using ascentMarked) with openingFit | nested
  · obtain ⟨_, _, openingFit⟩ := openingFit
    have bad := ray_match_length_le openingFit
    simp only [List.reverse_reverse, extra, List.length_replicate, List.length_reverse] at bad
    omega
  obtain ⟨nested⟩ := nested
  obtain ⟨lastWest, westAt, westKind⟩ := turn_at_append (w := big) (pre := arms)
    (turn := .west) (post := valleyLabels left.reverse) shape
  obtain ⟨opening, openingAt, readOpening⟩ := ray_interval_of_append
    (w := big) (pre := arms ++ [Junction.west]) (rays := left.reverse) (post := [])
    (by simpa only [List.append_nil, List.append_assoc] using shape)
  have lastWestPos : lastWest.val = extra.length + right.length + ascent.length + middle.length + 3 := by
    simp only [westAt, arms, valleyLabels, List.length_append, List.length_map, List.length_reverse,
      List.length_cons, List.length_nil]
    omega
  have openingStart : opening.start = lastWest.val + 1 := by simp [openingAt, westAt]
  have cBegin₀ : pos.c.start = extra.length + right.length + 2 := by
    have := pos.aEnd
    have := pos.aStart
    have := pos.bBeg
    have := pos.bEnd
    have := pos.cBeg
    simp only [List.length_reverse] at *
    omega
  have bBegin₀ : pos.d.start = extra.length + right.length + ascent.length + 3 := by
    have := pos.cEnd
    have := pos.dBeg
    simp only [List.length_reverse] at *
    omega
  have bEnd : pos.d.start + middle.reverse.length = lastWest.val := by
    simp only [bBegin₀, lastWestPos, List.length_reverse]
    omega
  have cBegin : pos.c.start = interval.start + c.reversed.start := by
    have bound := c.fits
    simp only [interval, reverseWord_length, JunctionInterval.reversed, suffix, valleyLabels,
      List.length_cons, List.length_append, List.length_nil, List.length_map]
    omega
  have bBegin : pos.d.start = interval.start + b.reversed.start := by
    have bound := b.fits
    simp only [interval, reverseWord_length, JunctionInterval.reversed, suffix, valleyLabels,
      List.length_cons, List.length_append, List.length_nil, List.length_map]
    omega
  have preserves (p q : StackAssembly.Wall w.length) :
      (extended.wallRank (interval.wall p)).val < (extended.wallRank (interval.wall q)).val ↔
        (layout.reverse.wallRank p).val < (layout.reverse.wallRank q).val := by
    simpa only [Fin.rev_rev, TunnelWallOrder.reverse] using compares (p.1, p.2.rev) (q.1, q.2.rev)
  have hostAtEnd {cLen bLen : Nat} (cLenEq : cLen = ascent.length) (bLenEq : bLen = middle.length)
      (ci : JunctionInterval big.length cLen) (bi : JunctionInterval big.length bLen)
      (cAt : ci.start = interval.start + c.reversed.start) (bAt : bi.start = interval.start + b.reversed.start)
      (path : ci.RayProjection bi extended) (pathStart : path.host 0 = Fin.last cLen)
      (rays : ∀ j, (big.get (ci.junction j)).switchWalls = true) :
      (path.host (Fin.last bLen)).val = (high.host 0).rev.val := by
    subst cLen
    subst bLen
    have sameC : ci = c.reversed.shiftedInto interval := by
      cases ci
      exact (JunctionInterval.mk.injEq _ _ _ _).mpr cAt
    have sameB : bi = b.reversed.shiftedInto interval := by
      cases bi
      exact (JunctionInterval.mk.injEq _ _ _ _).mpr bAt
    subst ci
    subst bi
    let shifted := JunctionInterval.RayProjection.to_shift c.reversed interval preserves high.reverse_traversal
    have sameStart : path.host 0 = shifted.host 0 := by
      rw [pathStart]
      change _ = (high.host (0 : Fin (middle.length + 1)).rev).rev
      rw [Fin.rev_zero, highEnd, Fin.rev_zero]
    have eq := path.host_eq_of_start shifted rays sameStart (Fin.last middle.length)
    have same := congrArg Fin.val eq
    change (path.host (Fin.last middle.length)).val = (high.host (Fin.last middle.length).rev).rev.val at same
    rwa [Fin.rev_last] at same
  have ascentRays (j : Fin ascent.reverse.length) : (big.get (pos.c.junction j)).switchWalls = true := by
    rw [pos.readC]
    cases ascent.reverse.get j <;> rfl
  have sameValue := hostAtEnd List.length_reverse List.length_reverse pos.c pos.d cBegin bBegin
    nested.crossings.descentHosts nested.crossings.descentBegins ascentRays
  let oldGap : Fin (w.length + 1) := ⟨left.length, by simp [w, valleyLabels]⟩
  have sameOpening : interval.gap oldGap.rev = lastWest.succ := by
    apply Fin.ext
    simp only [interval, JunctionInterval.gap, oldGap, Fin.val_rev, Fin.val_succ, reverseWord_length,
      lastWestPos, suffix, w, valleyLabels, List.length_cons, List.length_append, List.length_map, List.length_nil]
    omega
  have sameHost : interval.gap (c.gap (high.host 0)).rev =
      pos.c.gap (nested.crossings.descentHosts.host (Fin.last middle.reverse.length)) := by
    apply Fin.ext
    change interval.start + (c.gap (high.host 0)).rev.val =
      pos.c.start + (nested.crossings.descentHosts.host (Fin.last middle.reverse.length)).val
    rw [cBegin, sameValue]
    have highBound := (high.host 0).isLt
    have cFits := c.fits
    simp only [Fin.val_rev, JunctionInterval.gap, JunctionInterval.reversed]
    omega
  have inside : pos.c.ContainsGap extended (nested.crossings.descentHosts.host (Fin.last middle.reverse.length))
      lastWest.succ := by
    change InsideTunnel (wallInterval extended.wallRank lastWest.succ)
      (wallInterval extended.wallRank (pos.c.gap (nested.crossings.descentHosts.host (Fin.last middle.reverse.length))))
    rw [← sameOpening, ← sameHost]
    exact ⟨(compares (false, c.gap (high.host 0)) (false, oldGap)).mpr originalInside.1,
      (compares (true, oldGap) (true, c.gap (high.host 0))).mpr originalInside.2⟩
  obtain ⟨beforeB, underA, underB, beyondD, firstRead, finalRead, openFit, descentFit, ascentFit⟩ :=
    JunctionInterval.arrangable_of_nested_valley_of_opening_inside opening nested.crossings readOpening pos.readD
      ascentRays (by simpa using List.length_pos_of_ne_nil starts)
      (by simpa using List.length_pos_of_ne_nil hasMiddle) pos.vKind westKind pos.cEnd pos.dBeg bEnd
      openingStart inside
  exact ⟨beforeB, underA, nested.before, underB, beyondD, firstRead,
    nested.split.trans (congrArg (nested.before ++ ·) finalRead),
    by simpa only [List.reverse_reverse] using openFit, descentFit,
    by simpa only [List.reverse_reverse] using ascentFit⟩

open RayDiagram RayMatching in
private theorem two_east_with_leading_west_extreme_finish_of_exposed_suffix
    (leading : List Junction) (noEast : .east ∉ leading)
    (left middle right : List Ray) (marked : middle ≠ []) :
    let suffix := (valleyLabels left ++ [Junction.east]) ++ (valleyLabels middle ++ [Junction.east] ++ valleyLabels right)
    let w := leading ++ suffix
    (∃ (first : Bool) (layout : TunnelWallOrder first (valleyLabels middle ++ [Junction.east] ++ valleyLabels right).get), layout.TerminalPageExposed) →
    ∃ (pre : List Run) (last : Run),
      check (pre ++ [last]) = true ∧ word (pre ++ [last]) = w ∧
        ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left := by
  intro suffix w exposed
  obtain ⟨pre, ending, checked, read, direction, highest, _, extreme⟩ :=
    two_east_reversed_extreme_start_and_highest_finish left middle right marked exposed
  have noWest : .west ∉ reverseWord leading := by
    intro mem
    obtain ⟨j, hj, eq⟩ := List.mem_map.mp mem
    have east : j = .east := by cases j <;> simp_all [Junction.reverseTurn]
    exact noEast (east ▸ List.mem_reverse.mp hj)
  obtain ⟨first, rest, extended, tag, separated⟩ :=
    exists_check_append_no_west_of_highest_forward_preserving_start checked highest direction extreme
      (reverseWord leading) noWest
  have reversed : word (first :: rest) = reverseWord w := by
    change word (first :: rest) = reverseWord (leading ++ suffix)
    rw [tag, reverseWord_append, read]
  obtain ⟨before, last, checked', reads, outside⟩ := exists_check_reverseWord_of_extreme_start
    (RunConnections.of_check extended) (RunConditions.of_check extended) separated
  rw [reversed, reverseWord_reverseWord] at reads
  exact ⟨before, last, checked', reads, outside⟩

open RayDiagram RayMatching in
/-- A leading word without east turns can precede an exposed double
descent. In reverse it forms a descending cone attached to the right
of the two ascents, leaving their initial endpoint extreme. -/
theorem two_east_with_leading_west_extreme_finish_of_terminal_exposure
    (leading : List Junction) (noEast : .east ∉ leading)
    (left middle right : List Ray) (marked : middle ≠ []) :
    let suffix := (valleyLabels left ++ [Junction.east]) ++ (valleyLabels middle ++ [Junction.east] ++ valleyLabels right)
    let w := leading ++ suffix
    (∃ (first : Bool) (layout : TunnelWallOrder first w.get), layout.TerminalPageExposed) →
    ∃ (pre : List Run) (last : Run),
      check (pre ++ [last]) = true ∧ word (pre ++ [last]) = w ∧
        ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left := by
  intro suffix w exposed
  have split : w = (leading ++ (valleyLabels left ++ [Junction.east])) ++
      (valleyLabels middle ++ [Junction.east] ++ valleyLabels right) := by
    simp only [w, suffix, List.append_assoc]
  rw [split] at exposed
  exact two_east_with_leading_west_extreme_finish_of_exposed_suffix leading noEast left middle right marked
    (terminalExposure_of_suffix (u := leading ++ (valleyLabels left ++ [Junction.east]))
      (v := valleyLabels middle ++ [Junction.east] ++ valleyLabels right) exposed)

open RayDiagram RayMatching in
private theorem double_descent_extreme_finish_of_left_match
    (leading : List Junction) (noEast : .east ∉ leading)
    (left middle floor : List Ray) (marked : middle ≠ []) :
    let descent := valleyLabels middle ++ [Junction.east] ++ valleyLabels floor
    let w := (leading ++ (valleyLabels left ++ [Junction.east])) ++ descent
    ∀ {net : Int}, Arrangable 0 net middle.reverse floor →
    ∃ (pre : List Run) (last : Run),
      check (pre ++ [last]) = true ∧ word (pre ++ [last]) = w ∧
        ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left := by
  intro descent w net fit
  have atWest := terminalExposure_of_matched_valley_at_west marked fit
  have suffix := (terminalExposure_append_west_iff descent).mp ⟨false, atWest⟩
  have drawing :=
    two_east_with_leading_west_extreme_finish_of_exposed_suffix leading noEast left middle floor marked suffix
  obtain ⟨before, ending, checked, read, extreme⟩ := drawing
  exact ⟨before, ending, checked, by rw [read]; simp only [w, descent, List.append_assoc], extreme⟩

private theorem reverseWord_valleyLabels (rays : List RayMatching.Ray) :
    reverseWord (valleyLabels rays) = valleyLabels rays.reverse :=
  reverseWord_ray_labels rays

open RayDiagram RayMatching in
/-- The ray suffix after the last turn reads exactly the marks of the final run. -/
theorem final_rays_of_word_suffix {pre : List Run} {last : Run}
    {frontWord : List Junction} {turn : Junction} {rays : List Ray}
    (kind : turn.switchWalls = false)
    (read : word (pre ++ [last]) = frontWord ++ [turn] ++ valleyLabels rays) :
    last.marks.map Prod.snd = rays := by
  have keep (rs : List Ray) : (valleyLabels rs).takeWhile Junction.switchWalls = valleyLabels rs := by
    induction rs with
    | nil => rfl
    | cons r tail ih =>
      cases r
      · exact congrArg (List.cons .north) ih
      · exact congrArg (List.cons .south) ih
  let leadingRays := fun w : List Junction => w.reverse.takeWhile Junction.switchWalls
  have readsSuffix (head : List Junction) (j : Junction) (jTurn : j.switchWalls = false) (rs : List Ray) :
      leadingRays (head ++ [j] ++ valleyLabels rs) = valleyLabels rs.reverse := by
    simp only [leadingRays, List.reverse_append, List.reverse_singleton, List.singleton_append,
      valleyLabels, ← List.map_reverse]
    rw [show List.map (fun r : Ray => if r = .north then Junction.north else Junction.south) rs.reverse =
      valleyLabels rs.reverse from rfl, List.takeWhile_append, keep]
    simp [jTurn]
  have readMarks : last.marks.map (fun m => if m.2 = Ray.north then Junction.north else Junction.south) =
      valleyLabels (last.marks.map Prod.snd) := by
    simp only [valleyLabels, List.map_map, Function.comp_def]
  have lastRead : leadingRays (word (pre ++ [last])) = valleyLabels (last.marks.map Prod.snd).reverse := by
    by_cases empty : pre = []
    · subst pre
      rw [show word ([] ++ [last]) = valleyLabels (last.marks.map Prod.snd) by
        simpa only [List.nil_append, word, List.append_nil] using readMarks]
      simpa only [leadingRays, valleyLabels, ← List.map_reverse] using keep (last.marks.map Prod.snd).reverse
    · obtain ⟨past, former, rfl⟩ : ∃ (past : List Run) (former : Run), pre = past ++ [former] :=
        ⟨pre.dropLast, pre.getLast empty, (List.dropLast_append_getLast empty).symm⟩
      rw [word_snoc_run, readMarks]
      exact readsSuffix _ _ (by split <;> rfl) _
  have labels := lastRead.symm.trans ((congrArg leadingRays read).trans (readsSuffix frontWord turn kind rays))
  have readRays : (last.marks.map Prod.snd).reverse = rays.reverse := by
    have leftInverse (xs : List Ray) :
        (valleyLabels xs).map (fun j => if j = .north then Ray.north else Ray.south) = xs := by
      induction xs with
      | nil => rfl
      | cons r tail ih => cases r <;> simp_all [valleyLabels]
    have := congrArg (List.map (fun j => if j = .north then Ray.north else Ray.south)) labels
    simpa only [leftInverse] using this
  simpa only [List.reverse_reverse] using congrArg List.reverse readRays

open RayDiagram RayMatching in
/-- An anchored opening match lets the third descent retain an extreme
endpoint. The new highest ascent in reverse stops at the matched suffix. -/
theorem three_east_extreme_finish_of_anchored_matches (left middle inner floor : List Ray)
    (marked : inner ≠ []) {openingNet net : Int}
    (opening : Arrangable 0 openingNet left.reverse middle)
    (closing : Arrangable 0 net inner.reverse floor) :
    ∃ (pre : List Run) (last : Run), check (pre ++ [last]) = true ∧
      word (pre ++ [last]) = valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.east] ++
        valleyLabels inner ++ [Junction.east] ++ valleyLabels floor ∧
      ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left := by
  let descent := (valleyLabels middle ++ [Junction.east]) ++ (valleyLabels inner ++ [Junction.east] ++ valleyLabels floor)
  let whole := valleyLabels left ++ [Junction.east] ++ descent
  have exposed := (terminalExposure_append_west_iff (valleyLabels inner ++ [Junction.east] ++ valleyLabels floor)).mp
    ⟨false, terminalExposure_of_matched_valley_at_west marked closing⟩
  obtain ⟨pre, last, valid, read, forward, high, _, extreme⟩ :=
    two_east_reversed_extreme_start_and_highest_finish middle inner floor marked exposed
  have readLast : word (pre ++ [last]) = (valleyLabels floor.reverse ++ [Junction.west] ++ valleyLabels inner.reverse) ++
      [Junction.west] ++ valleyLabels middle.reverse := by
    rw [read]
    simp only [reverseWord_append, reverseWord_valleyLabels,
      show reverseWord [Junction.east] = [Junction.west] from rfl, List.append_assoc]
  have marks := final_rays_of_word_suffix (turn := .west) rfl readLast
  obtain ⟨suffix, part, fits⟩ := opening.reverse_matches_suffix
  obtain ⟨head, tail, checked, tag, start⟩ := exists_check_append_matched_suffix_west_of_highest_forward
    valid high forward extreme (marks.symm ▸ part) (by simpa only [List.reverse_reverse] using fits)
  have reversed : word (head :: tail) = reverseWord whole := by
    rw [tag, show word (pre ++ [last]) = reverseWord descent from read]
    change reverseWord descent ++ [Junction.west] ++ valleyLabels left.reverse = reverseWord whole
    simp only [whole, reverseWord_append, reverseWord_valleyLabels,
      show reverseWord [Junction.east] = [Junction.west] from rfl, List.append_assoc]
  have layout := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  simp only [simpleCenterline, Bool.and_eq_true, List.head?_cons, Option.map_some, Option.getD_some] at layout
  have heading : head.forward = true := layout.1.1.1.1.1.2
  obtain ⟨before, ending, valid', read', outside⟩ := exists_check_reverseWord_of_extreme_start
    (RunConnections.of_check checked) (RunConditions.of_check checked)
    (by simpa only [heading, ite_true] using start)
  rw [reversed, reverseWord_reverseWord] at read'
  exact ⟨before, ending, valid', by simpa only [whole, descent, List.append_assoc] using read', outside⟩

open RayDiagram RayMatching in
/-- The whole-run balanced match is an anchored match with zero final balance. -/
theorem three_east_extreme_finish_of_matches (left middle inner floor : List Ray) (marked : inner ≠ [])
    {net : Int} (opening : Arrangable 0 0 left middle.reverse)
    (closing : Arrangable 0 net inner.reverse floor) :
    ∃ (pre : List Run) (last : Run), check (pre ++ [last]) = true ∧
      word (pre ++ [last]) = valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.east] ++
        valleyLabels inner ++ [Junction.east] ++ valleyLabels floor ∧
      ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left :=
  three_east_extreme_finish_of_anchored_matches left middle inner floor marked
    (by simpa only [List.reverse_reverse] using opening.reverse) closing

open RayDiagram RayMatching in
private theorem two_east_then_west_extreme_finish_of_left_match
    (leading : List Junction) (noEast : .east ∉ leading)
    (left middle floor right : List Ray) (marked : middle ≠ []) :
    let descent := valleyLabels middle ++ [Junction.east] ++ valleyLabels floor
    let w := (leading ++ (valleyLabels left ++ [Junction.east])) ++ (descent ++ ([Junction.west] ++ valleyLabels right))
    ∀ {net : Int}, Arrangable 0 net middle.reverse floor →
    ∃ (pre : List Run) (last : Run),
      check (pre ++ [last]) = true ∧ word (pre ++ [last]) = w ∧
        ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left := by
  intro descent w net fit
  obtain ⟨before, ending, valid, reads, extreme⟩ :=
    double_descent_extreme_finish_of_left_match leading noEast left middle floor marked fit
  obtain ⟨before, ending, good, wordEq, outside⟩ :=
    check_append_no_east_of_extreme_finish valid extreme ([Junction.west] ++ valleyLabels right) (by
      intro mem
      rcases List.mem_cons.mp mem with eq | mem
      · cases eq
      · obtain ⟨r, _, eq⟩ := List.mem_map.mp mem
        cases r <;> cases eq)
  exact ⟨before, ending, good, by rw [wordEq, reads]; simp only [w, descent, List.append_assoc], outside⟩

open RayDiagram RayMatching in
/-- Terminal exposure of the final valley gives an exposed single-east
suffix for the double descent. After drawing the double descent with
an extreme finish, append the final west turn and rays there. -/
theorem two_east_then_west_extreme_finish_of_terminal_exposure
    (leading : List Junction) (noEast : .east ∉ leading)
    (left middle floor right : List Ray) (marked : middle ≠ []) :
    let descent := valleyLabels middle ++ [Junction.east] ++ valleyLabels floor
    let w := (leading ++ (valleyLabels left ++ [Junction.east])) ++ (descent ++ ([Junction.west] ++ valleyLabels right))
    (∃ (first : Bool) (layout : TunnelWallOrder first w.get), layout.TerminalPageExposed) →
    ∃ (pre : List Run) (last : Run),
      check (pre ++ [last]) = true ∧ word (pre ++ [last]) = w ∧
        ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left := by
  intro descent w exposed
  let valley := valleyLabels middle ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++ valleyLabels right
  have split : w = (leading ++ (valleyLabels left ++ [Junction.east])) ++ valley := by
    simp only [w, descent, valley, List.append_assoc]
  have exposedValley : ∃ (first : Bool) (layout : TunnelWallOrder first
      ((leading ++ (valleyLabels left ++ [Junction.east])) ++ valley).get), layout.TerminalPageExposed :=
    split ▸ exposed
  obtain ⟨phase, layout, free⟩ := terminalExposure_of_suffix (v := valley) exposedValley
  obtain ⟨pre, last, checked, read, highest⟩ :=
    (valley_terminal_exposure_iff_highest_finish phase middle floor right marked).mp ⟨layout, free⟩
  obtain ⟨net, fit⟩ := left_match_of_clear_valley_finish checked read marked
    (fun s mem above => ((highest s mem).not_gt above).elim)
  exact two_east_then_west_extreme_finish_of_left_match leading noEast left middle floor right marked fit

open RayMatching in
private theorem double_descent_valley_cases
    (leading : List Junction) (noEast : .east ∉ leading)
    (left middle floor right : List Ray) (ends : right ≠ []) :
    let w := (leading ++ (valleyLabels left ++ [Junction.east])) ++
      (valleyLabels middle ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++ valleyLabels right)
    ((∃ net, Arrangable 0 net middle.reverse floor) ∨ (∃ net, Arrangable 0 net right floor.reverse)) →
    (∃ net, Arrangable 0 net middle.reverse floor) ∨ ArrangedValleyContinuation w := by
  intro w fit
  rcases fit with
    ⟨net, fit⟩ | ⟨net, fit⟩
  · exact Or.inl ⟨net,fit⟩
  · let suffix := valleyLabels middle.reverse ++ [Junction.west] ++ valleyLabels left.reverse ++ reverseWord leading
    have noWest : .west ∉ reverseWord leading := by
      intro mem
      obtain ⟨j, hj, eq⟩ := List.mem_map.mp mem
      have east : j = .east := by cases j <;> simp_all [Junction.reverseTurn]
      exact noEast (east ▸ List.mem_reverse.mp hj)
    have ordered : ¬ [Junction.east, Junction.west] <+ suffix := by
      have raysNoEast (rays : List Ray) : .east ∉ valleyLabels rays := by
        intro mem
        obtain ⟨r, _, eq⟩ := List.mem_map.mp mem
        cases r <;> cases eq
      have noEast' : .east ∉ valleyLabels middle.reverse ++ [Junction.west] ++ valleyLabels left.reverse := by
        simp [List.mem_append, raysNoEast]
      intro bad
      obtain ⟨as, bs, split, alignA, alignB⟩ := List.sublist_append_iff.mp bad
      cases as with
      | nil =>
        have same : [Junction.east, Junction.west] = bs := split
        exact noWest (alignB.subset (same ▸ (by simp : Junction.west ∈ [Junction.east, Junction.west])))
      | cons a tail =>
        have eq : a = Junction.east := by simpa using (congrArg List.head? split.symm)
        exact noEast' (eq ▸ alignA.subset (by simp))
    have turnE : reverseWord [Junction.east] = [Junction.west] := rfl
    have turnW : reverseWord [Junction.west] = [Junction.east] := rfl
    have labels (rays : List Ray) : reverseWord (valleyLabels rays) = valleyLabels rays.reverse :=
      reverseWord_ray_labels rays
    have backwards : reverseWord w =
        (valleyLabels right.reverse ++ [Junction.east] ++ valleyLabels floor.reverse ++ [Junction.west]) ++ suffix := by
      simp only [w, suffix, reverseWord_append, labels, turnE, turnW, List.append_assoc]
    exact Or.inr ⟨right.reverse, floor.reverse, suffix, net, by simpa using ends, by simpa using fit,
      ordered, Or.inr backwards⟩

open RayMatching in
private theorem double_descent_valley_matches_of_flatFoldable (first : Bool)
    (leading : List Junction) (noEast : .east ∉ leading)
    (left middle floor right : List Ray) (marked : middle ≠ []) (ends : right ≠ []) :
    let w := (leading ++ (valleyLabels left ++ [Junction.east])) ++
      (valleyLabels middle ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++ valleyLabels right)
    FlatFoldable (Assignment.fromJunctions first w.get) →
    (∃ net, Arrangable 0 net middle.reverse floor) ∨ ArrangedValleyContinuation w := by
  intro w folded
  let valley := valleyLabels middle ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++ valleyLabels right
  have factor : w = (leading ++ (valleyLabels left ++ [Junction.east])) ++ (valley ++ []) :=
    congrArg ((leading ++ (valleyLabels left ++ [Junction.east])) ++ ·) (List.append_nil valley).symm
  have foldedValley := flatFoldable_of_factor first (leading ++ (valleyLabels left ++ [Junction.east])) valley []
    (factor ▸ folded)
  have accepted := solveWordCached_complete_of_valley first middle floor right marked ends foldedValley
  exact double_descent_valley_cases leading noEast left middle floor right ends
    ((solveWordCached_iff_arrangable_valley middle floor right marked ends).mp accepted)

open RayDiagram RayMatching in
/-- Restrict a flat fold to its last valley. A left-arm match draws the
double descent first, while a right-arm match gives an anchored valley
followed by a cone in the opposite traversal direction. -/
theorem solveWordCached_complete_of_double_descent_valley (first : Bool)
    (leading : List Junction) (noEast : .east ∉ leading)
    (left middle floor right : List Ray) (marked : middle ≠ []) (ends : right ≠ []) :
    let w := (leading ++ (valleyLabels left ++ [Junction.east])) ++
      (valleyLabels middle ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++ valleyLabels right)
    FlatFoldable (Assignment.fromJunctions first w.get) → solveWordCached w = true := by
  intro w folded
  rcases double_descent_valley_matches_of_flatFoldable first leading noEast left middle floor right marked ends folded
    with ⟨net,fit⟩ | arranged
  · obtain ⟨before, last, checked, read, _⟩ :=
      two_east_then_west_extreme_finish_of_left_match leading noEast left middle floor right marked fit
    have wordEq : word (before ++ [last]) = w := by
      rw [read]
      simp only [w, List.append_assoc]
    exact (AcceptedGap.solveWordCached_iff_diagram w).mpr ⟨before ++ [last], wordEq, checked⟩
  · exact (arranged.accepted_and_folded first).1

open RayDiagram RayMatching in
private theorem highest_finish_cap_of_double_descent_match
    (leading : List Junction) (noEast : .east ∉ leading)
    (left middle floor : List Ray) (marked : middle ≠ [])
    {net : Int} (fit : Arrangable 0 net middle.reverse floor) :
    ∃ (pre : List RayDiagram.Run) (last : RayDiagram.Run), check (pre ++ [last]) = true ∧
      word (pre ++ [last]) = ((leading ++ (valleyLabels left ++ [Junction.east])) ++
        (valleyLabels middle ++ [Junction.east] ++ valleyLabels floor)) ++ [Junction.west] ∧
      ∀ s ∈ pre, s.height < last.height := by
  obtain ⟨pre,last,checked,read,extreme⟩ :=
    double_descent_extreme_finish_of_left_match leading noEast left middle floor marked fit
  let descent := (leading ++ (valleyLabels left ++ [Junction.east])) ++
    (valleyLabels middle ++ [Junction.east] ++ valleyLabels floor)
  change word (pre ++ [last]) = descent at read
  have clear : ∀ s ∈ pre, last.height < s.height → s.covers last.finish = false := by
    intro s mem _
    have beyond := extreme s mem
    cases direction : last.forward
    · have lt : last.finish < s.left := by simpa only [direction, Bool.false_eq_true, ite_false] using beyond
      simp [Run.covers, lt.not_ge]
    · have lt : s.right < last.finish := by simpa only [direction, ite_true] using beyond
      simp [Run.covers, lt.not_ge]
  exact (exists_check_highest_finish_west_iff descent).mpr ⟨pre,last,checked,read,clear⟩

private theorem no_valley_append_of_no_east_of_no_west
    {u v : List Junction} (noEast : .east ∉ u) (noWest : .west ∉ v) :
    ¬ [Junction.east,Junction.west] <+ u ++ v := by
  intro valley
  obtain ⟨left,right,eq,before,after⟩ := List.sublist_append_iff.mp valley
  cases left with
  | nil =>
    have same : [Junction.east,Junction.west] = right := eq
    exact noWest (after.subset (same ▸ (by simp : Junction.west ∈ [Junction.east,Junction.west])))
  | cons a rest =>
    have same : a = Junction.east := by simpa using congrArg List.head? eq.symm
    exact noEast (same ▸ before.subset (List.mem_cons_self : a ∈ a :: rest))

open RayDiagram RayMatching in
/-- An anchored opening match suffices for completeness of an
east-east-east-west valley. Either the final arm matches its floor,
or the first three turns draw an extreme finish before the last ascent. -/
theorem solveWordCached_complete_of_anchored_three_descents_and_ascent (first : Bool)
    (left middle inner floor right : List Ray) (marked : inner ≠ []) (ends : right ≠ [])
    {openingNet : Int} (opening : Arrangable 0 openingNet left.reverse middle) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.east] ++
      valleyLabels inner ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++ valleyLabels right
    FlatFoldable (Assignment.fromJunctions first w.get) → solveWordCached w = true := by
  intro w folded
  let front := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.east]
  let valley := valleyLabels inner ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++ valleyLabels right
  have split : w = front ++ (valley ++ []) := by simp only [w, front, valley, List.append_nil, List.append_assoc]
  have small := flatFoldable_of_factor first front valley [] (split ▸ folded)
  have alternatives := (solveWordCached_iff_arrangable_valley inner floor right marked ends).mp
    (solveWordCached_complete_of_valley first inner floor right marked ends small)
  have raysNoEast (rays : List Ray) : .east ∉ valleyLabels rays := by
    intro occurs
    obtain ⟨ray, _, h⟩ := List.mem_map.mp occurs
    cases ray <;> cases h
  rcases alternatives with ⟨net, closing⟩ | ⟨net, closing⟩
  · obtain ⟨pre, last, valid, read, outside⟩ :=
      three_east_extreme_finish_of_anchored_matches left middle inner floor marked opening closing
    have noEast : .east ∉ [Junction.west] ++ valleyLabels right := by simp [raysNoEast]
    obtain ⟨before, ending, checked, read', _⟩ :=
      check_append_no_east_of_extreme_finish valid outside ([Junction.west] ++ valleyLabels right) noEast
    exact (AcceptedGap.solveWordCached_iff_diagram w).mpr
      ⟨before ++ [ending], by simpa only [read, w, List.append_assoc] using read', checked⟩
  · let suffix := valleyLabels inner.reverse ++ [Junction.west] ++ valleyLabels middle.reverse ++
      [Junction.west] ++ valleyLabels left.reverse
    have noEast : .east ∉ suffix := by simp [suffix, raysNoEast]
    have read : reverseWord w =
        (valleyLabels right.reverse ++ [Junction.east] ++ valleyLabels floor.reverse ++ [Junction.west]) ++ suffix := by
      simp only [w, suffix, reverseWord_append, reverseWord_valleyLabels,
        show reverseWord [Junction.east] = [Junction.west] from rfl, show reverseWord [Junction.west] = [Junction.east] from rfl,
        List.append_assoc]
    have accepted := accepted_and_folded_of_arranged_valley_continuation first
      (left := right.reverse) (middle := floor.reverse) (by simpa using ends)
      (by simpa only [List.reverse_reverse] using closing) suffix
      (fun sub => noEast (sub.subset (by simp)))
    rw [← solveWordCached_reverseWord w, read]
    exact accepted.1

open RayMatching in
/-- A whole-run balanced opening match also gives completeness. -/
theorem solveWordCached_complete_of_three_descents_and_ascent (first : Bool)
    (left middle inner floor right : List Ray) (marked : inner ≠ []) (ends : right ≠ [])
    (opening : Arrangable 0 0 left middle.reverse) :
    let w := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.east] ++
      valleyLabels inner ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++ valleyLabels right
    FlatFoldable (Assignment.fromJunctions first w.get) → solveWordCached w = true :=
  solveWordCached_complete_of_anchored_three_descents_and_ascent first left middle inner floor right marked ends
    (by simpa only [List.reverse_reverse] using opening.reverse)

open RayMatching in
/-- Three descents followed by an ascent with an anchored opening match. -/
def MatchedTripleDescentValley (w : List Junction) : Prop :=
  ∃ left middle inner floor right : List Ray, inner ≠ [] ∧ right ≠ [] ∧
    (∃ net, Arrangable 0 net left.reverse middle) ∧
    w = valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.east] ++
      valleyLabels inner ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++ valleyLabels right

theorem MatchedTripleDescentValley.complete_either_direction {w : List Junction}
    (shape : MatchedTripleDescentValley w ∨ MatchedTripleDescentValley (reverseWord w))
    (first : Bool) (folded : FlatFoldable (Assignment.fromJunctions first w.get)) :
    solveWordCached w = true := by
  rcases shape with ⟨left, middle, inner, floor, right, marked, ends, ⟨_, opening⟩, rfl⟩ | shape
  · exact solveWordCached_complete_of_anchored_three_descents_and_ascent first left middle inner floor right
      marked ends opening folded
  · rw [← solveWordCached_reverseWord w]
    have foldBack := (flatFoldable_iff_reverseWord first w).mp folded
    obtain ⟨left, middle, inner, floor, right, marked, ends, ⟨_, opening⟩, read⟩ := shape
    rw [read] at foldBack ⊢
    exact solveWordCached_complete_of_anchored_three_descents_and_ascent first left middle inner floor right
      marked ends opening foldBack

open RayMatching in
/-- A double descent followed by a double ascent can use either match
of its middle valley, with west turns before the descent and east
turns after the ascent. -/
theorem highestFinishSplice_of_double_descent_double_ascent (first : Bool)
    (leading trailing : List Junction) (noEast : .east ∉ leading) (noWest : .west ∉ trailing)
    (left down floor up right : List Ray) (hasDown : down ≠ []) (hasUp : up ≠ []) :
    let w := (leading ++ valleyLabels left ++ [Junction.east]) ++
      (valleyLabels down ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++ valleyLabels up) ++
      ([Junction.west] ++ valleyLabels right ++ trailing)
    FlatFoldable (Assignment.fromJunctions first w.get) → HighestFinishSplice w := by
  intro w folded
  let valley := valleyLabels down ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++ valleyLabels up
  let start := leading ++ valleyLabels left ++ [Junction.east]
  let finish := [Junction.west] ++ valleyLabels right ++ trailing
  have wRead : w = start ++ (valley ++ finish) := by simp only [w,start,valley,finish,List.append_assoc]
  have small := flatFoldable_of_factor first start valley finish (wRead ▸ folded)
  have accepted := solveWordCached_complete_of_valley first down floor up hasDown hasUp small
  have fits := (solveWordCached_iff_arrangable_valley down floor up hasDown hasUp).mp accepted
  have raysNoEast (rays : List Ray) : .east ∉ valleyLabels rays := by
    intro mem
    obtain ⟨r,_,eq⟩ := List.mem_map.mp mem
    cases r <;> cases eq
  have reverseNoEast : .east ∉ reverseWord trailing := no_east_in_reverseWord noWest
  have reverseNoWest : .west ∉ reverseWord leading := by
    intro mem
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp mem
    have east : j = .east := by cases j <;> simp_all [Junction.reverseTurn]
    exact noEast (east ▸ List.mem_reverse.mp hj)
  rcases fits with ⟨net,fit⟩ | ⟨net,fit⟩
  · have restNoEast : .east ∉ valleyLabels up ++ [Junction.west] ++ valleyLabels right := by simp [raysNoEast]
    have tail : ¬ [Junction.east,Junction.west] <+
        ((valleyLabels up ++ [Junction.west] ++ valleyLabels right) ++ trailing) :=
      no_valley_append_of_no_east_of_no_west restNoEast noWest
    obtain ⟨pre,last,valid,read,highest⟩ :=
      highest_finish_cap_of_double_descent_match leading noEast left down floor hasDown fit
    exact (show HighestFinishContinuation w from
      ⟨pre,last,_,valid,highest,tail,Or.inl (by simp only [w,read,List.append_assoc])⟩).splice
  · have restNoEast : .east ∉ valleyLabels down.reverse ++ [Junction.west] ++ valleyLabels left.reverse := by
      simp [raysNoEast]
    have tail : ¬ [Junction.east,Junction.west] <+
        ((valleyLabels down.reverse ++ [Junction.west] ++ valleyLabels left.reverse) ++ reverseWord leading) :=
      no_valley_append_of_no_east_of_no_west restNoEast reverseNoWest
    obtain ⟨pre,last,valid,read,highest⟩ :=
      highest_finish_cap_of_double_descent_match (reverseWord trailing) reverseNoEast
        right.reverse up.reverse floor.reverse (by simpa using hasUp)
        (by simpa only [List.reverse_reverse] using fit)
    have labels (rays : List Ray) : reverseWord (valleyLabels rays) = valleyLabels rays.reverse :=
      reverseWord_ray_labels rays
    have backwards : reverseWord w = RayDiagram.word (pre ++ [last]) ++
        ((valleyLabels down.reverse ++ [Junction.west] ++ valleyLabels left.reverse) ++ reverseWord leading) := by
      simp only [w,read,reverseWord_append,labels,
        show reverseWord [Junction.east] = [Junction.west] from rfl, show reverseWord [Junction.west] = [Junction.east] from rfl,
        List.append_assoc]
    exact (show HighestFinishContinuation w from
      ⟨pre,last,_,valid,highest,tail,Or.inr backwards⟩).splice

open RayMatching in
theorem solveWordCached_complete_of_double_descent_double_ascent (first : Bool)
    (leading trailing : List Junction) (noEast : .east ∉ leading) (noWest : .west ∉ trailing)
    (left down floor up right : List Ray) (hasDown : down ≠ []) (hasUp : up ≠ []) :
    let w := (leading ++ valleyLabels left ++ [Junction.east]) ++
      (valleyLabels down ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++ valleyLabels up) ++
      ([Junction.west] ++ valleyLabels right ++ trailing)
    FlatFoldable (Assignment.fromJunctions first w.get) → solveWordCached w = true := by
  intro w folded
  exact (highestFinishSplice_of_double_descent_double_ascent first leading trailing noEast noWest
    left down floor up right hasDown hasUp folded).accepted

open RayMatching in
private theorem double_descent_valley_split_of_exposed_descent
    (leading : List Junction) (left middle floor right : List Ray) :
    let descent := (leading ++ (valleyLabels left ++ [Junction.east])) ++ (valleyLabels middle ++ [Junction.east] ++ valleyLabels floor)
    let w := descent ++ ([Junction.west] ++ valleyLabels right)
    ((∃ net, Arrangable 0 net middle.reverse floor) ∨ ArrangedValleyContinuation w) →
    ((∃ net, Arrangable 0 net middle.reverse floor) →
      ∃ (phase : Bool) (layout : TunnelWallOrder phase descent.get), layout.TerminalPageExposed) →
    HasTerminalExposureSplit w := by
  intro descent w fit expose
  rcases fit with leftMatch | arranged
  · obtain ⟨phase,layout,exposed⟩ := expose leftMatch
    have noEast' : .east ∉ [Junction.west] ++ valleyLabels right := by
      intro mem
      rcases List.mem_cons.mp mem with same | mem
      · cases same
      · obtain ⟨r, _, same⟩ := List.mem_map.mp mem
        cases r <;> cases same
    exact ⟨w,[],phase,false,by simp [reverseWord],
      layout.exists_layout_append_no_east_of_terminal_page exposed noEast',empty_terminalExposure⟩
  · exact arranged.hasTerminalExposureSplit

open RayDiagram RayMatching in
private theorem double_descent_valley_split_of_cases
    (leading : List Junction) (noEast : .east ∉ leading)
    (left middle floor right : List Ray) (marked : middle ≠ []) (ends : right ≠ []) :
    let descent := (leading ++ (valleyLabels left ++ [Junction.east])) ++ (valleyLabels middle ++ [Junction.east] ++ valleyLabels floor)
    let w := descent ++ ([Junction.west] ++ valleyLabels right)
    ((∃ net, Arrangable 0 net middle.reverse floor) ∨ ArrangedValleyContinuation w) →
    (∀ short : List Junction, short.length < w.length → CheckedComponentOrders short) →
    HasTerminalExposureSplit w := by
  intro descent w fit smaller
  apply double_descent_valley_split_of_exposed_descent leading left middle floor right fit
  rintro ⟨net,fit⟩
  obtain ⟨pre,last,checked,read,extreme⟩ :=
    double_descent_extreme_finish_of_left_match leading noEast left middle floor marked fit
  have length : (descent ++ [Junction.west]).length < w.length := by
    have positive := List.length_pos_of_ne_nil ends
    simp only [w, valleyLabels, List.length_append, List.length_map, List.length_singleton]
    omega
  change word (pre ++ [last]) = descent at read
  have cap : CheckedComponentOrders (word (pre ++ [last]) ++ [Junction.west]) :=
    congrArg (· ++ [Junction.west]) read.symm ▸ smaller _ length
  obtain ⟨layout, exposed⟩ := (show ∃ layout : TunnelWallOrder false descent.get, layout.TerminalPageExposed from
    read ▸ terminal_page_exposed_of_extreme_finish false checked extreme cap)
  exact ⟨false,layout,exposed⟩

open RayDiagram RayMatching in
/-- The split for a double descent valley needs component orders only
on the shorter double descent with its west cap. -/
theorem HasTerminalExposureSplit.of_double_descent_valley_of_smaller_orders
    (first : Bool) (leading : List Junction) (noEast : .east ∉ leading)
    (left middle floor right : List Ray) (marked : middle ≠ []) (ends : right ≠ []) :
    let descent := (leading ++ (valleyLabels left ++ [Junction.east])) ++ (valleyLabels middle ++ [Junction.east] ++ valleyLabels floor)
    let w := descent ++ ([Junction.west] ++ valleyLabels right)
    FlatFoldable (Assignment.fromJunctions first w.get) →
    (∀ short : List Junction, short.length < w.length → CheckedComponentOrders short) →
    HasTerminalExposureSplit w := by
  intro descent w folded smaller
  have eq : w = (leading ++ (valleyLabels left ++ [Junction.east])) ++
      (valleyLabels middle ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++ valleyLabels right) := by
    simp only [w, descent, List.append_assoc]
  rcases double_descent_valley_matches_of_flatFoldable first leading noEast left middle floor right marked ends
    (eq ▸ folded) with leftFit | arranged
  · exact double_descent_valley_split_of_cases leading noEast left middle floor right marked ends (Or.inl leftFit) smaller
  · exact (eq.symm ▸ arranged : ArrangedValleyContinuation w).hasTerminalExposureSplit

open RayMatching in
private theorem double_descent_valley_matches_of_solveWordCached
    (leading : List Junction) (noEast : .east ∉ leading)
    (left middle floor right : List Ray) (marked : middle ≠ []) (ends : right ≠ []) :
    let descent := (leading ++ (valleyLabels left ++ [Junction.east])) ++ (valleyLabels middle ++ [Junction.east] ++ valleyLabels floor)
    let w := descent ++ ([Junction.west] ++ valleyLabels right)
    solveWordCached w = true → (∃ net, Arrangable 0 net middle.reverse floor) ∨ ArrangedValleyContinuation w := by
  intro descent w accepted
  let front := leading ++ (valleyLabels left ++ [Junction.east])
  let valley := valleyLabels middle ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++ valleyLabels right
  have eq : w = front ++ valley := by simp only [w, descent, front, valley, List.append_assoc]
  have factor : valley <:+: w := by
    rw [eq, ← List.append_nil (front ++ valley), List.append_assoc]
    exact List.infix_append' front valley []
  have fit := arranged_valley_factor_of_solveWordCached accepted marked ends factor
  have found : (∃ net, Arrangable 0 net middle.reverse floor) ∨ ArrangedValleyContinuation (front ++ valley) :=
    double_descent_valley_cases leading noEast left middle floor right ends fit
  exact eq.symm ▸ found

open RayMatching in
/-- Soundness for a double descent valley follows from the last
valley's match and component orders on the shorter capped prefix. -/
theorem solveWordCached_sound_of_double_descent_valley_of_smaller_orders
    (first : Bool) (leading : List Junction) (noEast : .east ∉ leading)
    (left middle floor right : List Ray) (marked : middle ≠ []) (ends : right ≠ []) :
    let descent := (leading ++ (valleyLabels left ++ [Junction.east])) ++ (valleyLabels middle ++ [Junction.east] ++ valleyLabels floor)
    let w := descent ++ ([Junction.west] ++ valleyLabels right)
    solveWordCached w = true →
    (∀ short : List Junction, short.length < w.length → CheckedComponentOrders short) →
    FlatFoldable (Assignment.fromJunctions first w.get) := by
  intro descent w accepted smaller
  have cases := double_descent_valley_matches_of_solveWordCached leading noEast left middle floor right
    marked ends accepted
  exact (double_descent_valley_split_of_cases leading noEast left middle floor right marked ends cases smaller).flatFoldable first

open RayMatching in
/-- The capped double descent with no letters before its first east
turn. Its two initial walls may be covered, but no single link on the
preceding page separates them. -/
def HasDoubleDescentCap (middle floor : List Ray) : Prop :=
  let seed := [Junction.east] ++ (valleyLabels middle ++ [Junction.east] ++ valleyLabels floor) ++ [Junction.west]
  ∃ (phase : Bool) (layout : TunnelWallOrder phase seed.get), layout.InitialWallsSameRegion ∧
    ∀ p ≠ Fin.last seed.length, InsideTunnel (wallInterval layout.wallRank p)
      (wallInterval layout.wallRank (Fin.last seed.length))

open RayMatching in
/-- The capped suffix suffices for terminal exposure with arbitrary
rays before the descent and arbitrary earlier west turns. -/
theorem HasDoubleDescentCap.terminalExposure
    {middle floor : List Ray} (cap : HasDoubleDescentCap middle floor)
    (leading : List Junction) (noEast : .east ∉ leading) (left : List Ray) :
    let descent := (leading ++ (valleyLabels left ++ [Junction.east])) ++
      (valleyLabels middle ++ [Junction.east] ++ valleyLabels floor)
    ∃ (phase : Bool) (layout : TunnelWallOrder phase descent.get), layout.TerminalPageExposed := by
  intro descent
  let seed := [Junction.east] ++ (valleyLabels middle ++ [Junction.east] ++ valleyLabels floor) ++ [Junction.west]
  have ready : ∃ (phase : Bool) (layout : TunnelWallOrder phase seed.get),
      layout.InitialWallsSameRegion ∧ ∀ p ≠ Fin.last seed.length,
        InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank (Fin.last seed.length)) := cap
  have noEast' : .east ∉ leading ++ valleyLabels left := by
    intro mem
    obtain ⟨r,_,eq⟩ := List.mem_map.mp ((List.mem_append.mp mem).resolve_left noEast)
    cases r <;> cases eq
  obtain ⟨phase,layout,_,encloses⟩ :=
    TunnelWallOrder.prepend_no_east_with_initial_region_and_cap (word := seed) (by simp [seed])
      ready (leading ++ valleyLabels left) noEast'
  have read : (leading ++ valleyLabels left) ++ seed = descent ++ [Junction.west] := by
    simp only [descent,seed,List.append_assoc]
  apply (enclosing_west_iff_terminal_exposure descent).mp
  let witnesses (w : List Junction) := TurnContraction.HasEnclosingEnd w.get true
  have witness : witnesses ((leading ++ valleyLabels left) ++ seed) := ⟨phase,layout,encloses⟩
  exact read ▸ witness

open RayMatching in
/-- To finish soundness for this family it suffices to construct the
capped order of the bare double descent whenever its inner arm matches.
The leading west turns and ray run are handled by the static extension. -/
theorem solveWordCached_correct_of_double_descent_valley_of_cap
    (first : Bool) (leading : List Junction) (noEast : .east ∉ leading)
    (left middle floor right : List Ray) (marked : middle ≠ []) (ends : right ≠ [])
    (cap : (∃ net, Arrangable 0 net middle.reverse floor) → HasDoubleDescentCap middle floor) :
    let descent := (leading ++ (valleyLabels left ++ [Junction.east])) ++ (valleyLabels middle ++ [Junction.east] ++ valleyLabels floor)
    let w := descent ++ ([Junction.west] ++ valleyLabels right)
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  intro descent w
  constructor
  · intro accepted
    have cases := double_descent_valley_matches_of_solveWordCached leading noEast left middle floor right
      marked ends accepted
    exact (double_descent_valley_split_of_exposed_descent leading left middle floor right cases
      (fun fit => (cap fit).terminalExposure leading noEast left)).flatFoldable first
  · have read : w = (leading ++ (valleyLabels left ++ [Junction.east])) ++
        (valleyLabels middle ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++ valleyLabels right) := by
      simp only [w,descent,List.append_assoc]
    exact read.symm ▸ solveWordCached_complete_of_double_descent_valley first leading noEast
      left middle floor right marked ends

open RayMatching in
/-- Matching the descending arm supplies the capped double descent. -/
theorem HasDoubleDescentCap.of_match {middle floor : List Ray} (marked : middle ≠ [])
    {net : Int} (fit : Arrangable 0 net middle.reverse floor) : HasDoubleDescentCap middle floor := by
  obtain ⟨layout,region,encloses⟩ := valley_arrangement_has_capped_east marked fit false
  exact ⟨false,layout,region,encloses⟩

open RayMatching in
/-- The cached solver is correct for a double descent followed by one
west turn, with arbitrary earlier west turns. -/
theorem solveWordCached_correct_of_double_descent_valley
    (first : Bool) (leading : List Junction) (noEast : .east ∉ leading)
    (left middle floor right : List Ray) (marked : middle ≠ []) (ends : right ≠ []) :
    let descent := (leading ++ (valleyLabels left ++ [Junction.east])) ++ (valleyLabels middle ++ [Junction.east] ++ valleyLabels floor)
    let w := descent ++ ([Junction.west] ++ valleyLabels right)
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) :=
  solveWordCached_correct_of_double_descent_valley_of_cap first leading noEast left middle floor right
    marked ends (fun ⟨_,fit⟩ => HasDoubleDescentCap.of_match marked fit)

open RayMatching in
theorem HasTerminalExposureSplit.of_double_descent_valley
    (first : Bool) (leading : List Junction) (noEast : .east ∉ leading)
    (left middle floor right : List Ray) (marked : middle ≠ []) (ends : right ≠ []) :
    let descent := (leading ++ (valleyLabels left ++ [Junction.east])) ++ (valleyLabels middle ++ [Junction.east] ++ valleyLabels floor)
    let w := descent ++ ([Junction.west] ++ valleyLabels right)
    FlatFoldable (Assignment.fromJunctions first w.get) → HasTerminalExposureSplit w := by
  intro descent w folded
  have accepted := (solveWordCached_correct_of_double_descent_valley first leading noEast left middle floor right
    marked ends).mpr folded
  have cases := double_descent_valley_matches_of_solveWordCached leading noEast left middle floor right
    marked ends accepted
  exact double_descent_valley_split_of_exposed_descent leading left middle floor right cases
    (fun ⟨_,fit⟩ => (HasDoubleDescentCap.of_match marked fit).terminalExposure leading noEast left)

open RayMatching in
/-- When a double descent is followed by a double ascent, the middle
valley's match exposes a capped descent in one of the two traversals. -/
theorem solveWordCached_correct_of_double_descent_double_ascent (first : Bool)
    (leading trailing : List Junction) (noEast : .east ∉ leading) (noWest : .west ∉ trailing)
    (left down floor up right : List Ray) (hasDown : down ≠ []) (hasUp : up ≠ []) :
    let w := (leading ++ valleyLabels left ++ [Junction.east]) ++
      (valleyLabels down ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++ valleyLabels up) ++
      ([Junction.west] ++ valleyLabels right ++ trailing)
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  intro w
  refine ⟨?_,solveWordCached_complete_of_double_descent_double_ascent first leading trailing noEast noWest
    left down floor up right hasDown hasUp⟩
  intro accepted
  let valley := valleyLabels down ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++ valleyLabels up
  let front := leading ++ valleyLabels left ++ [Junction.east]
  let suffix := [Junction.west] ++ valleyLabels right ++ trailing
  have factor : valley <:+: w := ⟨front,suffix,by simp [w,front,valley,suffix,List.append_assoc]⟩
  have fits := arranged_valley_factor_of_solveWordCached accepted hasDown hasUp factor
  have raysNoEast (rays : List Ray) : .east ∉ valleyLabels rays := by
    intro mem
    obtain ⟨r,_,eq⟩ := List.mem_map.mp mem
    cases r <;> cases eq
  have fromExposed {word front ending : List Junction} (read : word = front ++ ending)
      (exposed : ∃ (phase : Bool) (layout : TunnelWallOrder phase front.get), layout.TerminalPageExposed)
      (tail : ¬ [Junction.east,Junction.west] <+ ending) : HasTerminalExposureSplit word := by
    obtain ⟨phase,layout,free⟩ := exposed
    have split := HasTerminalExposureSplit.of_exposed_peak ⟨layout,free⟩ empty_terminalExposure tail
    simpa only [reverseWord,List.reverse_nil,List.map_nil,List.append_nil,← read] using split
  rcases fits with ⟨net,fit⟩ | ⟨net,fit⟩
  · let descent := (leading ++ (valleyLabels left ++ [Junction.east])) ++
      (valleyLabels down ++ [Junction.east] ++ valleyLabels floor)
    let ending := ([Junction.west] ++ valleyLabels up ++ [Junction.west] ++ valleyLabels right) ++ trailing
    have exposed := (HasDoubleDescentCap.of_match hasDown fit).terminalExposure leading noEast left
    have read : w = descent ++ ending := by simp only [w,descent,ending,List.append_assoc]
    have rest : .east ∉ [Junction.west] ++ valleyLabels up ++ [Junction.west] ++ valleyLabels right := by simp [raysNoEast]
    exact (fromExposed read exposed (no_valley_append_of_no_east_of_no_west rest noWest)).flatFoldable first
  · have reverseNoEast : .east ∉ reverseWord trailing := no_east_in_reverseWord noWest
    have reverseNoWest : .west ∉ reverseWord leading := by
      intro mem
      obtain ⟨j,hj,eq⟩ := List.mem_map.mp mem
      have east : j = .east := by cases j <;> simp_all [Junction.reverseTurn]
      exact noEast (east ▸ List.mem_reverse.mp hj)
    let descent := (reverseWord trailing ++ (valleyLabels right.reverse ++ [Junction.east])) ++
      (valleyLabels up.reverse ++ [Junction.east] ++ valleyLabels floor.reverse)
    let ending := ([Junction.west] ++ valleyLabels down.reverse ++ [Junction.west] ++ valleyLabels left.reverse) ++ reverseWord leading
    have rematch : Arrangable 0 net up.reverse.reverse floor.reverse := by simpa only [List.reverse_reverse] using fit
    have exposed := (HasDoubleDescentCap.of_match (by simpa using hasUp) rematch).terminalExposure
      (reverseWord trailing) reverseNoEast right.reverse
    have labels (rays : List Ray) : reverseWord (valleyLabels rays) = valleyLabels rays.reverse :=
      reverseWord_ray_labels rays
    have read : reverseWord w = descent ++ ending := by
      simp only [w,descent,ending,reverseWord_append,labels,
        show reverseWord [Junction.east] = [Junction.west] from rfl, show reverseWord [Junction.west] = [Junction.east] from rfl,List.append_assoc]
    have rest : .east ∉ [Junction.west] ++ valleyLabels down.reverse ++ [Junction.west] ++ valleyLabels left.reverse := by
      simp [raysNoEast]
    have reverseSplit := fromExposed read exposed (no_valley_append_of_no_east_of_no_west rest reverseNoWest)
    have split : HasTerminalExposureSplit w := by simpa only [reverseWord_reverseWord] using reverseSplit.reverse
    exact split.flatFoldable first

open RayMatching in
private theorem double_descent_ascent_descent_of_matches (first : Bool)
    (opening down floor up right : List Ray) (hasDown : down ≠ [])
    (fitCases : (∃ net, Arrangable 0 net down.reverse floor) ∨
      ∃ pre underLast beyondLast : List Ray, floor = pre ++ (underLast ++ beyondLast) ∧
        Arrangable 0 0 right underLast ∧ Arrangable 0 0 up.reverse (right ++ beyondLast)) :
    let w := valleyLabels opening ++ [Junction.east] ++ valleyLabels down ++ [Junction.east] ++
      valleyLabels floor ++ [Junction.west] ++ valleyLabels up ++ [Junction.east] ++ valleyLabels right
    solveWordCached w = true ∧ FlatFoldable (Assignment.fromJunctions first w.get) := by
  intro w
  rcases fitCases with ⟨net,fit⟩ | ⟨pre,underLast,beyondLast,floorRead,fitLast,fitAscent⟩
  · let tail := valleyLabels up ++ [Junction.east] ++ valleyLabels right
    have noWest : .west ∉ tail := by simp [tail,no_west_in_ray_labels]
    have noValley : ¬ [Junction.east,Junction.west] <+ tail := fun bad => noWest (bad.subset (by simp))
    obtain ⟨pre,last,checked,read,highest⟩ :=
      highest_finish_cap_of_double_descent_match [] (by simp) opening down floor hasDown fit
    have shape : HighestFinishContinuation w :=
      ⟨pre,last,tail,checked,highest,noValley,Or.inl (by simp only [w,read,tail,List.nil_append,List.append_assoc])⟩
    let descent := ([] ++ (valleyLabels opening ++ [Junction.east])) ++
      (valleyLabels down ++ [Junction.east] ++ valleyLabels floor)
    have exposure := (HasDoubleDescentCap.of_match hasDown fit).terminalExposure [] (by simp) opening
    obtain ⟨phase,layout,free⟩ := exposure
    have peak : ¬ [Junction.east,Junction.west] <+ [Junction.west] ++ tail :=
      no_valley_append_of_no_east_of_no_west (by simp) noWest
    have split := HasTerminalExposureSplit.of_exposed_peak (u := descent)
      (middle := [Junction.west] ++ tail) (v := []) ⟨layout,free⟩ empty_terminalExposure peak
    have whole : HasTerminalExposureSplit w := by
      simpa only [reverseWord,List.reverse_nil,List.map_nil,List.append_nil,descent,tail,w,
        List.nil_append,List.append_assoc] using split
    exact ⟨shape.splice.accepted,whole.flatFoldable first⟩
  · by_cases marked : right ≠ []
    · have clear : .west ∉ valleyLabels opening ++ [Junction.east] ++ valleyLabels down := by
        simp [no_west_in_ray_labels]
      have shape : ArrangedNestedValleyPrefix w :=
        ⟨valleyLabels opening ++ [Junction.east] ++ valleyLabels down,pre,underLast,beyondLast,up,right,
          clear,marked,fitLast,fitAscent,Or.inl (by simp only [w,floorRead,List.append_assoc])⟩
      exact shape.accepted_and_folded first
    · have empty : right = [] := not_not.mp marked
      subst right
      let descent := ([] ++ (valleyLabels opening ++ [Junction.east])) ++
        (valleyLabels down ++ [Junction.east] ++ valleyLabels floor)
      let core := descent ++ ([Junction.west] ++ valleyLabels up)
      have read : w = core ++ [Junction.east] := by simp [w,core,descent,valleyLabels,List.append_assoc]
      by_cases hasUp : up ≠ []
      · have reverseFit : Arrangable 0 0 up beyondLast.reverse := by
          simpa only [List.nil_append,List.reverse_reverse,Int.neg_zero] using fitAscent.reverse
        have rest : Arrangable 0 (balance (underLast.reverse ++ pre.reverse)) []
            (underLast.reverse ++ pre.reverse) := .done (by simp)
        have fit : Arrangable 0 (balance (underLast.reverse ++ pre.reverse)) up floor.reverse := by
          rw [floorRead,List.reverse_append,List.reverse_append,List.append_assoc]
          simpa only [List.append_nil,Int.neg_zero] using reverseFit.append rest
        have alternatives := double_descent_valley_cases [] (by simp) opening down floor up hasUp
          (Or.inr ⟨_,fit⟩)
        have coreCases : (∃ net, Arrangable 0 net down.reverse floor) ∨ ArrangedValleyContinuation core := by
          simpa only [core,descent,List.append_assoc] using alternatives
        have expose := double_descent_valley_split_of_exposed_descent [] opening down floor up coreCases
          (fun ⟨_,fit⟩ => (HasDoubleDescentCap.of_match hasDown fit).terminalExposure [] (by simp) opening)
        have folded := expose.flatFoldable first
        have accept := (solveWordCached_correct_of_double_descent_valley first [] (by simp)
          opening down floor up hasDown hasUp).mpr folded
        rw [read]
        exact ⟨solveWordCached_append_turn accept true,
          (flatFoldable_iff_append_terminal_turns first core [Junction.east] (by simp)).mpr folded⟩
      · have upEmpty : up = [] := not_not.mp hasUp
        subst up
        have kind : ∀ j ∈ [Junction.west,Junction.east], j = Junction.east ∨ j = .west := by simp [or_comm]
        have noWest : .west ∉ descent := by simp [descent,no_west_in_ray_labels]
        have both : solveWordCached descent = true ∧ FlatFoldable (Assignment.fromJunctions first descent.get) := by
          have accept := solveWordCached_of_no_west descent noWest
          exact ⟨accept,(solveWordCached_iff_flatFoldable_of_no_west descent first noWest).mp accept⟩
        have tag : w = descent ++ [Junction.west,Junction.east] := by simp [read,core,valleyLabels,List.append_assoc]
        rw [tag]
        exact ⟨solveWordCached_append_turns both.1 kind,
          (flatFoldable_iff_append_terminal_turns first descent [Junction.west,Junction.east] kind).mpr both.2⟩


open RayDiagram RayMatching in
/-- A double descent, ascent and final descent is correct for arbitrary
ray runs around the turns when the run between the first two turns is nonempty. -/
private theorem solveWordCached_correct_of_marked_double_descent_ascent_descent (first : Bool)
    (opening down floor up right : List Ray) (hasDown : down ≠ []) :
    let w := valleyLabels opening ++ [Junction.east] ++ valleyLabels down ++ [Junction.east] ++
      valleyLabels floor ++ [Junction.west] ++ valleyLabels up ++ [Junction.east] ++ valleyLabels right
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  intro w
  let inner := valleyLabels down ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++
    valleyLabels up ++ [Junction.east] ++ valleyLabels right
  let lead := valleyLabels opening ++ [Junction.east]
  have shape : w = lead ++ inner := by simp only [w,lead,inner,List.append_assoc]
  have build := double_descent_ascent_descent_of_matches first opening down floor up right hasDown
  constructor
  · intro accepted
    obtain ⟨runs,read,checked⟩ := (AcceptedGap.solveWordCached_iff_diagram w).mp accepted
    obtain ⟨a,b,c,d,e,rfl,ab,bc,cd,de,marksB,marksC,tailRead⟩ :=
      read_double_descent_ascent_descent checked (by
        simpa only [w,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using read)
    have innerRead : word [b,c,d,e] = inner := by
      simpa only [inner,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using tailRead
    by_cases highest : d.height < a.height
    · let tail := [b,c,d,e]
      have high (s : Run) (sm : s ∈ tail) : s.height < a.height := by
        simp only [tail,List.mem_cons,List.not_mem_nil,or_false] at sm
        rcases sm with rfl | rfl | rfl | rfl <;> omega
      have maximal (s : Segment (a :: tail)) (root : s.run = a) : s.IsTop := by
        intro r within
        rcases List.mem_cons.mp r.runMem with atA | inTail
        · exact within.eq_of_height_eq checked (by simp only [Segment.height,root,atA])
        · exact ((high r.run inTail).not_ge (by simpa only [Segment.height,root] using within.height_le)).elim
      let bound := (abscissas tail).toFinset.sup id
      have checks := check_suffix_of_maximal_first_run (bound := bound) checked (by simp)
        (fun s sm x xm => Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨s,sm,xm⟩)))
        maximal
      have acceptInner := (AcceptedGap.solveWordCached_iff_diagram inner).mpr
        ⟨orientRight tail bound,(word_orientRight tail bound).trans innerRead,checks⟩
      exact (build (three_turn_rays_matches_of_solveWordCached down floor up right hasDown acceptInner)).2
    · let runs := [a,b,c,d,e]
      have lower : b.height < d.height := lt_of_lt_of_le ab (Nat.le_of_not_gt highest)
      have joinC := joins_of_check checked (by simp [runs] : (c,d) ∈ runs.zip runs.tail)
      have joinB := joins_of_check checked (by simp [runs] : (b,c) ∈ runs.zip runs.tail)
      simp only [joins,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,List.all_eq_true] at joinC joinB
      have far : b.covers c.finish = false := by
        simpa [Nat.min_eq_left cd.le,Nat.max_eq_right cd.le,bc,lower] using joinC.2 b (by simp)
      have turn (u : Run) (mem : u ∈ runs) (low : c.height < u.height) (high : u.height < b.height) :
          u.covers b.finish = false := by
        simpa [Nat.min_eq_right bc.le,Nat.max_eq_left bc.le,low,high] using joinB.2 u mem
      have marked : b.marks ≠ [] := fun eq => hasDown (marksB.symm.trans (by simp [eq]))
      have matchLeft := lower_outer_arm_arranged checked
        (by simp [runs] : b ∈ runs) (by simp [runs] : c ∈ runs) bc marked joinB.1.2 false joinB.1.1 far turn
      exact (build (Or.inl (by simpa only [Bool.false_eq_true,ite_false,marksB,marksC] using matchLeft))).2
  · intro folded
    have core := flatFoldable_of_factor first lead inner [] (by
      rwa [List.append_nil,← shape])
    have checkCore := (solveWordCached_iff_flatFoldable_of_alternating_three_turns first down floor up right).mpr core
    exact (build (three_turn_rays_matches_of_solveWordCached down floor up right hasDown checkCore)).1

open RayMatching in
/-- The cached solver is correct for the east-east-west-east turn
pattern with arbitrary ray runs at either end and between the turns. -/
theorem solveWordCached_correct_of_double_descent_ascent_descent (first : Bool)
    (opening down floor up right : List Ray) :
    let w := valleyLabels opening ++ [Junction.east] ++ valleyLabels down ++ [Junction.east] ++
      valleyLabels floor ++ [Junction.west] ++ valleyLabels up ++ [Junction.east] ++ valleyLabels right
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  intro w
  by_cases hasDown : down ≠ []
  · exact solveWordCached_correct_of_marked_double_descent_ascent_descent first opening down floor up right hasDown
  · have empty : down = [] := not_not.mp hasDown
    subst down
    let rest := valleyLabels floor ++ [Junction.west] ++ valleyLabels up ++ [Junction.east] ++ valleyLabels right
    have read : w = valleyLabels opening ++ Junction.east :: Junction.east :: rest := by
      simp only [w,rest,valleyLabels,List.map_nil,List.append_nil,List.append_assoc,List.cons_append,List.nil_append]
    have bound : ((valleyLabels opening ++ rest).filter (fun j => !j.switchWalls)).length ≤ 2 := by
      simp only [rest,List.filter_append,filter_valleyLabels_turns,List.filter_cons,List.filter_nil,
        List.nil_append,List.append_nil]
      decide
    have core := solveWordCached_iff_flatFoldable_of_at_most_two_turns first (valleyLabels opening ++ rest) bound
    have solver := solveWordCached_turn_pair_iff (valleyLabels opening) rest true
    have stack := TurnContraction.flatFoldable_turn_pair_iff first (valleyLabels opening) rest true
    rw [read]
    exact solver.trans (core.trans stack.symm)

/-- In a word with no valley and exactly two east turns, terminal
exposure supplies an extreme finish. -/
theorem no_valley_two_east_extreme_finish_of_terminal_exposure {w : List Junction}
    (reduced : TurnContraction.NoEqualTurnPair w) (noValley : ¬ [Junction.east, Junction.west] <+ w)
    (twoEast : (w.filter (fun j => j == .east)).length = 2)
    (exposed : ∃ (first : Bool) (layout : TunnelWallOrder first w.get), layout.TerminalPageExposed) :
    ∃ (pre : List RayDiagram.Run) (last : RayDiagram.Run),
      RayDiagram.check (pre ++ [last]) = true ∧ RayDiagram.word (pre ++ [last]) = w ∧
        ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left := by
  obtain ⟨leading, suffix, read, noEast, noWest⟩ := split_west_then_east noValley
  have leadingNone : leading.filter (fun j => j == .east) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j mem
    simp only [beq_iff_eq]
    exact fun eq => noEast (eq ▸ mem)
  have allEast : suffix.filter (fun j => !j.switchWalls) = suffix.filter (fun j => j == .east) := by
    apply List.filter_congr
    intro j mem
    cases j
    · rfl
    · rfl
    · rfl
    · exact (noWest mem).elim
  have suffixTwo : (suffix.filter (fun j => j == .east)).length = 2 := by
    simpa only [read, List.filter_append, leadingNone, List.nil_append] using twoEast
  obtain ⟨a,b,tag⟩ := List.length_eq_two.mp suffixTwo
  have east (j : Junction) (mem : j ∈ [a,b]) : j = .east := by
    have present : j ∈ suffix.filter (fun t => t == .east) := tag.symm ▸ mem
    exact beq_iff_eq.mp ((List.mem_filter.mp present).2)
  have aKind := east a (by simp)
  have bKind := east b (by simp)
  subst a
  subst b
  rw [← allEast] at tag
  obtain ⟨left,middle,right,shape⟩ := exists_ray_runs_of_two_turns tag
  have marked : middle ≠ [] := by
    rintro rfl
    exact reduced ⟨leading ++ valleyLabels left, valleyLabels right, true, by
      simp [read, shape, valleyLabels, List.append_assoc]⟩
  have wRead : w = leading ++ ((valleyLabels left ++ [Junction.east]) ++
      (valleyLabels middle ++ [Junction.east] ++ valleyLabels right)) := by
    simp only [read, shape, List.append_assoc]
  rw [wRead] at exposed ⊢
  exact two_east_with_leading_west_extreme_finish_of_terminal_exposure leading noEast left middle right
    marked exposed

/-- The final three turns are east, east, west. Every earlier turn is west. -/
def DoubleDescentValleyTail (w : List Junction) : Prop :=
  ∃ (leading suffix : List Junction), w = leading ++ suffix ∧ Junction.east ∉ leading ∧
    suffix.filter (fun j => !j.switchWalls) = [.east, .east, .west]

open RayMatching in
private theorem DoubleDescentValleyTail.ray_runs {w : List Junction}
    (tail : DoubleDescentValleyTail w) (reduced : TurnContraction.NoEqualTurnPair w) :
    ∃ (leading : List Junction) (left middle floor right : List Ray),
      .east ∉ leading ∧ middle ≠ [] ∧
      w = (leading ++ (valleyLabels left ++ [Junction.east])) ++
        (valleyLabels middle ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++ valleyLabels right) := by
  obtain ⟨leading, suffix, read, noEast, turns⟩ := tail
  obtain ⟨left,middle,floor,right,shape⟩ := exists_ray_runs_of_three_turns turns
  have marked : middle ≠ [] := by
    rintro rfl
    exact reduced ⟨leading ++ valleyLabels left, valleyLabels floor ++ [Junction.west] ++ valleyLabels right,
      true, by simp [read, shape, valleyLabels, List.append_assoc]⟩
  exact ⟨leading, left, middle, floor, right, noEast, marked, by simp only [read, shape, List.append_assoc]⟩

open RayDiagram RayMatching in
theorem DoubleDescentValleyTail.extreme_finish {w : List Junction}
    (tail : DoubleDescentValleyTail w) (reduced : TurnContraction.NoEqualTurnPair w)
    (exposed : ∃ (first : Bool) (layout : TunnelWallOrder first w.get), layout.TerminalPageExposed) :
    ∃ (pre : List Run) (last : Run),
      check (pre ++ [last]) = true ∧ word (pre ++ [last]) = w ∧
        ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left := by
  obtain ⟨leading,left,middle,floor,right,noEast,marked,rfl⟩ := tail.ray_runs reduced
  have wordEq : (leading ++ (valleyLabels left ++ [Junction.east])) ++
      (valleyLabels middle ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++ valleyLabels right) =
      (leading ++ (valleyLabels left ++ [Junction.east])) ++
        ((valleyLabels middle ++ [Junction.east] ++ valleyLabels floor) ++ ([Junction.west] ++ valleyLabels right)) := by
    simp only [List.append_assoc]
  exact wordEq.symm ▸ two_east_then_west_extreme_finish_of_terminal_exposure leading noEast
    left middle floor right marked (wordEq ▸ exposed)

open RayMatching in
theorem DoubleDescentValleyTail.complete {w : List Junction}
    (tail : DoubleDescentValleyTail w) (reduced : TurnContraction.NoEqualTurnPair w)
    (lastRay : w.getLast?.any Junction.switchWalls = true) (first : Bool)
    (folded : FlatFoldable (Assignment.fromJunctions first w.get)) :
    solveWordCached w = true := by
  obtain ⟨leading,left,middle,floor,right,noEast,marked,rfl⟩ := tail.ray_runs reduced
  have ends : right ≠ [] := by
    rintro rfl
    simp [valleyLabels, ← List.append_assoc, List.getLast?_append, Junction.switchWalls] at lastRay
  exact solveWordCached_complete_of_double_descent_valley first leading noEast left middle floor right marked ends folded

private theorem noEqualTurnPair_reverseWord {w : List Junction}
    (reduced : TurnContraction.NoEqualTurnPair w) : TurnContraction.NoEqualTurnPair (reverseWord w) := by
  rintro ⟨leading, trailing, east, read⟩
  have pair : reverseWord w = leading ++ TurnContraction.turnPair east ++ trailing := by
    simpa only [TurnContraction.turnPair, List.append_assoc, List.cons_append, List.nil_append] using read
  have backwards := congrArg reverseWord pair
  rw [reverseWord_reverseWord, reverseWord_append, reverseWord_append, TurnContraction.reverse_turnPair] at backwards
  exact reduced ⟨reverseWord trailing, reverseWord leading, !east,
    by simpa only [TurnContraction.turnPair, List.append_assoc, List.cons_append, List.nil_append] using backwards⟩

open RayMatching in
theorem DoubleDescentValleyTail.hasTerminalExposureSplit_of_smaller_orders {w : List Junction}
    (tail : DoubleDescentValleyTail w) (reduced : TurnContraction.NoEqualTurnPair w)
    (lastRay : w.getLast?.any Junction.switchWalls = true) (first : Bool)
    (folded : FlatFoldable (Assignment.fromJunctions first w.get))
    (smaller : ∀ short : List Junction, short.length < w.length → CheckedComponentOrders short) :
    HasTerminalExposureSplit w := by
  obtain ⟨leading,left,middle,floor,right,noEast,marked,rfl⟩ := tail.ray_runs reduced
  have ends : right ≠ [] := by
    rintro rfl
    simp [valleyLabels, ← List.append_assoc, List.getLast?_append, Junction.switchWalls] at lastRay
  let descent := (leading ++ (valleyLabels left ++ [Junction.east])) ++
    (valleyLabels middle ++ [Junction.east] ++ valleyLabels floor)
  have eq : (leading ++ (valleyLabels left ++ [Junction.east])) ++
      (valleyLabels middle ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++ valleyLabels right) =
      descent ++ ([Junction.west] ++ valleyLabels right) := by simp only [descent, List.append_assoc]
  rw [eq] at smaller ⊢
  exact HasTerminalExposureSplit.of_double_descent_valley_of_smaller_orders first leading noEast
    left middle floor right marked ends (eq ▸ folded) smaller

/-- The capped prefix is shorter in either traversal direction because
the original word has rays at both ends. -/
theorem HasTerminalExposureSplit.of_double_descent_valley_family {w : List Junction}
    (tail : DoubleDescentValleyTail w ∨ DoubleDescentValleyTail (reverseWord w))
    (reduced : TurnContraction.NoEqualTurnPair w)
    (head : w.head?.any Junction.switchWalls = true)
    (last : w.getLast?.any Junction.switchWalls = true) (first : Bool)
    (folded : FlatFoldable (Assignment.fromJunctions first w.get))
    (smaller : ∀ short : List Junction, short.length < w.length → CheckedComponentOrders short) :
    HasTerminalExposureSplit w := by
  rcases tail with forward | backward
  · exact forward.hasTerminalExposureSplit_of_smaller_orders reduced last first folded smaller
  · have reversed := backward.hasTerminalExposureSplit_of_smaller_orders (noEqualTurnPair_reverseWord reduced)
      (reverseWord_ray_endpoints head last).2 first ((flatFoldable_iff_reverseWord first w).mp folded)
      (fun short less => smaller short (less.trans_eq (reverseWord_length w)))
    simpa only [reverseWord_reverseWord] using reversed.reverse

open RayMatching in
theorem DoubleDescentValleyTail.solver_correct_of_smaller_orders {w : List Junction}
    (tail : DoubleDescentValleyTail w) (reduced : TurnContraction.NoEqualTurnPair w)
    (lastRay : w.getLast?.any Junction.switchWalls = true) (first : Bool)
    (smaller : ∀ short : List Junction, short.length < w.length → CheckedComponentOrders short) :
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  refine ⟨?_,tail.complete reduced lastRay first⟩
  obtain ⟨leading,left,middle,floor,right,noEast,marked,rfl⟩ := tail.ray_runs reduced
  have ends : right ≠ [] := by
    rintro rfl
    simp [valleyLabels, ← List.append_assoc, List.getLast?_append, Junction.switchWalls] at lastRay
  let descent := (leading ++ (valleyLabels left ++ [Junction.east])) ++
    (valleyLabels middle ++ [Junction.east] ++ valleyLabels floor)
  have eq : (leading ++ (valleyLabels left ++ [Junction.east])) ++
      (valleyLabels middle ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++ valleyLabels right) =
      descent ++ ([Junction.west] ++ valleyLabels right) := by simp only [descent, List.append_assoc]
  let correct (v : List Junction) := solveWordCached v = true → FlatFoldable (Assignment.fromJunctions first v.get)
  change correct _
  have out := solveWordCached_sound_of_double_descent_valley_of_smaller_orders first leading noEast
    left middle floor right marked ends
  exact eq.symm ▸ (show correct _ from fun yes => out yes (eq ▸ smaller))

open RayMatching in
theorem DoubleDescentValleyTail.solver_correct {w : List Junction}
    (tail : DoubleDescentValleyTail w) (reduced : TurnContraction.NoEqualTurnPair w)
    (lastRay : w.getLast?.any Junction.switchWalls = true) (first : Bool) :
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  obtain ⟨leading,left,middle,floor,right,noEast,marked,rfl⟩ := tail.ray_runs reduced
  have ends : right ≠ [] := by
    rintro rfl
    simp [valleyLabels, ← List.append_assoc, List.getLast?_append, Junction.switchWalls] at lastRay
  have read : (leading ++ (valleyLabels left ++ [Junction.east])) ++
      (valleyLabels middle ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++ valleyLabels right) =
      ((leading ++ (valleyLabels left ++ [Junction.east])) ++ (valleyLabels middle ++ [Junction.east] ++ valleyLabels floor)) ++
        ([Junction.west] ++ valleyLabels right) := by simp only [List.append_assoc]
  rw [read]
  exact solveWordCached_correct_of_double_descent_valley first leading noEast left middle floor right marked ends

private theorem reverseWord_filter_turns (w : List Junction) :
    (reverseWord w).filter (fun j => !j.switchWalls) =
      (w.filter (fun j => !j.switchWalls)).reverse.map Junction.reverseTurn := by
  simp only [reverseWord, List.filter_map, Function.comp_def, Junction.switchWalls_reverseTurn, List.filter_reverse]

open RayMatching in
private theorem exists_ray_runs_of_four_turns {w : List Junction} {a b c d : Junction}
    (read : w.filter (fun j => !j.switchWalls) = [a, b, c, d]) :
    ∃ left down floor up right : List Ray,
      w = valleyLabels left ++ [a] ++ valleyLabels down ++ [b] ++
        valleyLabels floor ++ [c] ++ valleyLabels up ++ [d] ++ valleyLabels right := by
  obtain ⟨pre, rest, rfl, rays, _, remaining⟩ := List.filter_eq_cons_iff.mp read
  obtain ⟨down, floor, up, right, rfl⟩ := exists_ray_runs_of_three_turns remaining
  clear read
  have starts : ∃ left : List Ray, pre = valleyLabels left := by
    induction pre with
    | nil => exact ⟨[], rfl⟩
    | cons j tail ih =>
      obtain ⟨left, rfl⟩ := ih (fun k hk => rays k (List.mem_cons_of_mem _ hk))
      have ok := rays j List.mem_cons_self
      cases j
      · exact ⟨.north :: left, rfl⟩
      · exact ⟨.south :: left, rfl⟩
      · exact (ok rfl).elim
      · exact (ok rfl).elim
  obtain ⟨left, rfl⟩ := starts
  exact ⟨left, down, floor, up, right, by simp [List.append_assoc]⟩

open RayDiagram RayMatching in
/-- Allow any leading west turns before an east-east-west-east
configuration. The inner three-turn match gives a highest finish
in one reading direction, where the remaining turns form a peak. -/
theorem highestFinishContinuation_of_double_descent_ascent_descent (first : Bool)
    (leading : List Junction) (noEast : .east ∉ leading)
    (opening down floor up right : List Ray) (hasDown : down ≠ []) :
    let w := leading ++ valleyLabels opening ++ [Junction.east] ++ valleyLabels down ++ [Junction.east] ++
      valleyLabels floor ++ [Junction.west] ++ valleyLabels up ++ [Junction.east] ++ valleyLabels right
    FlatFoldable (Assignment.fromJunctions first w.get) → HighestFinishContinuation w := by
  intro w folded
  let front := leading ++ valleyLabels opening ++ [Junction.east] ++ valleyLabels down
  let core := [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++ valleyLabels up ++ [Junction.east] ++ valleyLabels right
  have read : w = front ++ core := by simp only [w, front, core, List.append_assoc]
  have coreFactor : w = (leading ++ valleyLabels opening ++ [Junction.east]) ++
      ((valleyLabels down ++ core) ++ []) := by
    simp only [read, front, List.append_assoc, List.append_nil]
  have factor := flatFoldable_of_factor first (leading ++ valleyLabels opening ++ [Junction.east])
    (valleyLabels down ++ core) [] (coreFactor ▸ folded)
  have factorRead : valleyLabels down ++ core = valleyLabels down ++ [Junction.east] ++
      valleyLabels floor ++ [Junction.west] ++ valleyLabels up ++ [Junction.east] ++ valleyLabels right := by
    simp only [core, List.append_assoc]
  have accepted := (solveWordCached_iff_flatFoldable_of_alternating_three_turns
    first down floor up right).mpr (factorRead ▸ factor)
  rcases three_turn_rays_matches_of_solveWordCached down floor up right hasDown accepted with
    ⟨net, fit⟩ | ⟨pre, underLast, beyondLast, floorRead, fitLast, fitAscent⟩
  · let suffix := valleyLabels up ++ [Junction.east] ++ valleyLabels right
    have noWest : .west ∉ suffix := by simp [suffix, no_west_in_ray_labels]
    obtain ⟨pre, last, checked, tag, high⟩ :=
      highest_finish_cap_of_double_descent_match leading noEast opening down floor hasDown fit
    refine ⟨pre, last, suffix, checked, high, (fun valley => noWest (valley.subset (by simp))), Or.inl ?_⟩
    simp only [w, suffix, tag, List.append_assoc]
  · obtain ⟨bottom, foot, entry, far, middle, last, checked, tag, _⟩ :=
      exists_positioned_three_turn_rays_of_nested_match [] pre underLast beyondLast up right fitLast fitAscent
    conv at tag => rhs; rw [← floorRead]
    change _ = core at tag
    obtain ⟨pre, roof, valid, backwards, high⟩ := exists_check_reverseWord_of_highest_start checked (by
      intro r mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl
      · exact (by decide : 0 < 3)
      · exact (by decide : 2 < 3)
      · exact (by decide : 1 < 3))
    have reversePrefix : ¬ [Junction.east,Junction.west] <+ reverseWord front := by
      have noWest : .west ∉ valleyLabels opening ++ [Junction.east] ++ valleyLabels down := by
        simp [no_west_in_ray_labels]
      have reverseNoWest : .west ∉ reverseWord leading := by
        intro mem
        obtain ⟨j, hj, eq⟩ := List.mem_map.mp mem
        have east : j = .east := by cases j <;> simp_all [Junction.reverseTurn]
        exact noEast (east ▸ List.mem_reverse.mp hj)
      rw [show front = leading ++ (valleyLabels opening ++ [Junction.east] ++ valleyLabels down) from
        by simp only [front, List.append_assoc], reverseWord_append]
      exact no_valley_append_of_no_east_of_no_west (no_east_in_reverseWord noWest) reverseNoWest
    exact ⟨pre, roof, reverseWord front, valid, high, reversePrefix,
      Or.inr (by rw [read, reverseWord_append, backwards, tag])⟩

/-- The final four turns are east, east, west, east, with only west
turns before them. Ray runs can have any length. -/
def DoubleDescentAscentDescent (w : List Junction) : Prop :=
  ∃ (leading suffix : List Junction), w = leading ++ suffix ∧ Junction.east ∉ leading ∧
    suffix.filter (fun j => !j.switchWalls) = [.east, .east, .west, .east]

theorem DoubleDescentAscentDescent.highestFinishContinuation {w : List Junction}
    (shape : DoubleDescentAscentDescent w) (reduced : TurnContraction.NoEqualTurnPair w)
    (first : Bool) (folded : FlatFoldable (Assignment.fromJunctions first w.get)) :
    HighestFinishContinuation w := by
  obtain ⟨leading, suffix, rfl, noEast, turns⟩ := shape
  obtain ⟨opening, down, floor, up, right, rfl⟩ := exists_ray_runs_of_four_turns turns
  have marked : down ≠ [] := by
    rintro rfl
    apply reduced
    refine ⟨leading ++ valleyLabels opening,
      valleyLabels floor ++ [Junction.west] ++ valleyLabels up ++ [Junction.east] ++ valleyLabels right, true, ?_⟩
    simp [valleyLabels, List.append_assoc]
  have read : leading ++ (valleyLabels opening ++ [Junction.east] ++ valleyLabels down ++ [Junction.east] ++
      valleyLabels floor ++ [Junction.west] ++ valleyLabels up ++ [Junction.east] ++ valleyLabels right) =
      leading ++ valleyLabels opening ++ [Junction.east] ++ valleyLabels down ++ [Junction.east] ++
        valleyLabels floor ++ [Junction.west] ++ valleyLabels up ++ [Junction.east] ++ valleyLabels right := by
    simp only [List.append_assoc]
  rw [read] at folded ⊢
  exact highestFinishContinuation_of_double_descent_ascent_descent first
    leading noEast opening down floor up right marked folded

theorem DoubleDescentAscentDescent.complete_either_direction {w : List Junction}
    (shape : DoubleDescentAscentDescent w ∨ DoubleDescentAscentDescent (reverseWord w))
    (reduced : TurnContraction.NoEqualTurnPair w) (first : Bool)
    (folded : FlatFoldable (Assignment.fromJunctions first w.get)) :
    solveWordCached w = true := by
  rcases shape with forward | backward
  · exact (forward.highestFinishContinuation reduced first folded).accepted
  · rw [← solveWordCached_reverseWord w]
    exact (backward.highestFinishContinuation (noEqualTurnPair_reverseWord reduced) first
      ((flatFoldable_iff_reverseWord first w).mp folded)).accepted

/-- Both previously constructed four-turn configurations apply to any
word with their turn sequence and no adjacent equal turns. -/
theorem DoubleDescentFourTurns.solver_correct {w : List Junction}
    (shape : DoubleDescentFourTurns w) (reduced : TurnContraction.NoEqualTurnPair w) (first : Bool) :
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  have descentAscentDescent (v : List Junction)
      (read : v.filter (fun j => !j.switchWalls) = [.east, .east, .west, .east]) :
      solveWordCached v = true ↔ FlatFoldable (Assignment.fromJunctions first v.get) := by
    obtain ⟨left, down, floor, up, right, rfl⟩ := exists_ray_runs_of_four_turns read
    exact solveWordCached_correct_of_double_descent_ascent_descent first left down floor up right
  rcases shape with double | straight | backwards
  · obtain ⟨left, down, floor, up, right, rfl⟩ := exists_ray_runs_of_four_turns double
    have downMarked : down ≠ [] := by
      rintro rfl
      apply reduced
      refine ⟨valleyLabels left, valleyLabels floor ++ [Junction.west] ++ valleyLabels up ++ [Junction.west] ++ valleyLabels right,
        true, ?_⟩
      simp [valleyLabels, List.append_assoc]
    have upMarked : up ≠ [] := by
      rintro rfl
      apply reduced
      refine ⟨valleyLabels left ++ [Junction.east] ++ valleyLabels down ++ [Junction.east] ++ valleyLabels floor,
        valleyLabels right, false, ?_⟩
      simp [valleyLabels, List.append_assoc]
    let correct (v : List Junction) :=
      solveWordCached v = true ↔ FlatFoldable (Assignment.fromJunctions first v.get)
    change correct _
    have general := solveWordCached_correct_of_double_descent_double_ascent first [] [] (by simp) (by simp)
      left down floor up right downMarked upMarked
    change correct _ at general
    simpa only [List.nil_append, List.append_nil, List.append_assoc] using general
  · exact descentAscentDescent w straight
  · have read : (reverseWord w).filter (fun j => !j.switchWalls) = [.east, .east, .west, .east] := by
      rw [reverseWord_filter_turns, backwards]
      rfl
    rw [← solveWordCached_reverseWord w, flatFoldable_iff_reverseWord first w]
    exact descentAscentDescent _ read

/-- The cached solver is correct for reduced ray-ended words with at most three turns. -/
theorem solveWordCached_iff_flatFoldable_of_at_most_three_turns_of_reduced_ray_ends
    (first : Bool) (w : List Junction)
    (reduced : TurnContraction.NoEqualTurnPair w)
    (head : w.head?.any Junction.switchWalls = true)
    (last : w.getLast?.any Junction.switchWalls = true)
    (few : (w.filter (fun j => !j.switchWalls)).length ≤ 3) :
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  by_cases atMostTwo : (w.filter (fun j => !j.switchWalls)).length ≤ 2
  · exact solveWordCached_iff_flatFoldable_of_at_most_two_turns first w atMostTwo
  by_cases noValley : ¬ [Junction.east,Junction.west] <+ w
  · exact solveWordCached_iff_flatFoldable_of_no_east_before_west first noValley
  let turns := w.filter (fun j => !j.switchWalls)
  have count : turns.length = 3 := by
    change turns.length ≤ 3 at few
    change ¬ turns.length ≤ 2 at atMostTwo
    omega
  obtain ⟨a,b,c,read⟩ : ∃ a b c, turns = [a,b,c] := by
    match turns with
    | a :: b :: c :: rest =>
      have empty : rest = [] := List.length_eq_zero_iff.mp (by simpa using count)
      exact ⟨a,b,c,by rw [empty]⟩
    | [] | [_] | [_,_] => simp at count
  have isTurn (j : Junction) (mem : j ∈ [a,b,c]) : j = .east ∨ j = .west := by
    have present : j ∈ turns := read.symm ▸ mem
    have kind := (List.mem_filter.mp present).2
    cases j <;> simp_all [Junction.switchWalls]
  have valley : [Junction.east,Junction.west] <+ turns := by
    simpa [turns,Junction.switchWalls] using (not_not.mp noValley).filter (fun j => !j.switchWalls)
  have pattern : turns = [.east,.east,.west] ∨ turns = [.east,.west,.west] ∨
      turns = [.east,.west,.east] ∨ turns = [.west,.east,.west] := by
    rcases isTurn a (by simp) with rfl | rfl <;>
      rcases isTurn b (by simp) with rfl | rfl <;>
      rcases isTurn c (by simp) with rfl | rfl <;>
      rw [read] at valley ⊢ <;> first | decide | (exfalso; exact (by decide : ¬ _ <+ _) valley)
  have reverseCorrect : ∀ (v : List Junction), reverseWord w = v →
      (solveWordCached v = true ↔ FlatFoldable (Assignment.fromJunctions first v.get)) →
      (solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get)) := by
    intro v eq correct
    rw [← solveWordCached_reverseWord w, flatFoldable_iff_reverseWord first w, eq]
    exact correct
  rcases pattern with eeW | eWW | ewE | weW
  · have double : DoubleDescentValleyTail w := ⟨[],w,rfl,by simp,eeW⟩
    exact double.solver_correct reduced last first
  · have rev : (reverseWord w).filter (fun j => !j.switchWalls) = [.east,.east,.west] := by
      rw [reverseWord_filter_turns, show w.filter (fun j => !j.switchWalls) = _ from eWW]
      rfl
    apply reverseCorrect _ rfl
    have double : DoubleDescentValleyTail (reverseWord w) := ⟨[],_,rfl,by simp,rev⟩
    exact double.solver_correct (noEqualTurnPair_reverseWord reduced)
        (reverseWord_ray_endpoints head last).2 first
  · obtain ⟨left,middle,ascent,right,shape⟩ := exists_ray_runs_of_three_turns ewE
    exact (show AlternatingThreeTurnValley w from ⟨left,middle,ascent,right,Or.inl shape⟩).solver_correct first
  · have rev : (reverseWord w).filter (fun j => !j.switchWalls) = [.east,.west,.east] := by
      rw [reverseWord_filter_turns, show w.filter (fun j => !j.switchWalls) = _ from weW]
      rfl
    obtain ⟨left,middle,ascent,right,shape⟩ := exists_ray_runs_of_three_turns rev
    exact (show AlternatingThreeTurnValley w from ⟨left,middle,ascent,right,Or.inr shape⟩).solver_correct first

/-- Ray-ended reduced words with at most three turns are correct once
the component orders of shorter words are available. -/
theorem solveWordCached_iff_flatFoldable_of_at_most_three_turns_of_smaller_orders
    (first : Bool) (w : List Junction)
    (reduced : TurnContraction.NoEqualTurnPair w)
    (head : w.head?.any Junction.switchWalls = true)
    (last : w.getLast?.any Junction.switchWalls = true)
    (few : (w.filter (fun j => !j.switchWalls)).length ≤ 3)
    (_smaller : ∀ short : List Junction, short.length < w.length → CheckedComponentOrders short) :
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) :=
  solveWordCached_iff_flatFoldable_of_at_most_three_turns_of_reduced_ray_ends first w reduced head last few

/-- An initial turn leaves a core with at most two turns when the whole
word has at most three. -/
private theorem solveWordCached_iff_flatFoldable_of_three_turns_with_initial_turn
    (first : Bool) {w : List Junction}
    (few : (w.filter (fun j => !j.switchWalls)).length ≤ 3)
    (turn : w.head?.any Junction.switchWalls = false) :
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  cases w with
  | nil => exact solveWordCached_iff_flatFoldable_of_at_most_two_turns first [] (by decide)
  | cons j tail =>
    have kind : j.switchWalls = false := by simpa using turn
    have bound : (tail.filter (fun j => !j.switchWalls)).length ≤ 2 := by
      simp only [List.filter_cons, kind, Bool.not_false, ↓reduceIte, List.length_cons] at few
      omega
    have turns : ∀ k ∈ [j], k = .east ∨ k = .west := by
      intro k mem
      have eq := List.mem_singleton.mp mem
      subst k
      cases j <;> simp_all [Junction.switchWalls]
    let correct (u : List Junction) :=
      solveWordCached u = true ↔ FlatFoldable (Assignment.fromJunctions first u.get)
    have result : correct ([j] ++ (tail ++ [])) :=
      solveWordCached_iff_flatFoldable_of_at_most_two_core_turns first [j] tail [] bound turns (by simp)
    simpa only [correct, List.append_nil, List.cons_append, List.nil_append] using result

/-- The cached solver agrees with static flat foldability for every word
with at most three turns, for arbitrary ray-run lengths. -/
theorem solveWordCached_iff_flatFoldable_of_at_most_three_turns (first : Bool) (w : List Junction)
    (few : (w.filter (fun j => !j.switchWalls)).length ≤ 3) :
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  induction w using (measure (fun w : List Junction => w.length)).wf.induction with
  | h w ih =>
    by_cases reduced : TurnContraction.NoEqualTurnPair w
    · by_cases head : w.head?.any Junction.switchWalls = true
      · by_cases last : w.getLast?.any Junction.switchWalls = true
        · exact solveWordCached_iff_flatFoldable_of_at_most_three_turns_of_reduced_ray_ends
            first w reduced head last few
        · have revHead : (reverseWord w).head?.any Junction.switchWalls = false := by
            simp only [reverseWord, List.head?_map, List.head?_reverse, Option.any_map,
              Junction.switchWalls_reverseTurn]
            exact Bool.eq_false_iff.mpr last
          have revFew : ((reverseWord w).filter (fun j => !j.switchWalls)).length ≤ 3 := by
            rw [reverseWord_filter_turns, List.length_map, List.length_reverse]
            exact few
          rw [← solveWordCached_reverseWord w, flatFoldable_iff_reverseWord first w]
          exact solveWordCached_iff_flatFoldable_of_three_turns_with_initial_turn first revFew revHead
      · exact solveWordCached_iff_flatFoldable_of_three_turns_with_initial_turn first few (Bool.eq_false_iff.mpr head)
    · obtain ⟨leading,trailing,east,rfl⟩ := not_not.mp reduced
      have shorter : (leading ++ trailing).length <
          (leading ++ (TurnContraction.turnPair east ++ trailing)).length := by
        cases east <;> simp [TurnContraction.turnPair]
      have fewer : ((leading ++ trailing).filter (fun j => !j.switchWalls)).length ≤ 3 := by
        cases east <;>
          simp [List.filter_append, List.length_append, Junction.switchWalls] at few ⊢ <;> omega
      rw [solveWordCached_turn_pair_iff, TurnContraction.flatFoldable_turn_pair_iff]
      exact ih _ shorter fewer

/-- The assignment solver is correct for any map whose encoded word
has at most three east or west turns. -/
theorem solveAssignment_iff_flatFoldable_of_at_most_three_turns (first : Bool) (w : List Junction)
    (few : (w.filter (fun j => !j.switchWalls)).length ≤ 3) :
    solveAssignment (Assignment.fromJunctions first w.get) = true ↔
      FlatFoldable (Assignment.fromJunctions first w.get) := by
  simpa only [solveAssignment, Assignment.fromJunctions_junctions, List.map_get_finRange,
    Option.map_some, Option.getD_some] using solveWordCached_iff_flatFoldable_of_at_most_three_turns first w few

/-- Both orientations of a double descent followed by one west turn
are complete. The remaining north cases can exclude both. -/
theorem solveAssignment_complete_iff_excluding_double_descent_valleys :
    (∀ {n : Nat} (mv : Assignment (n + 1)), FlatFoldable mv → solveAssignment mv = true) ↔
      RemainingNorthCompletenessWith (fun w =>
        ¬ (DoubleDescentValleyTail w ∨ DoubleDescentValleyTail (reverseWord w)) →
        FlatFoldable (Assignment.fromJunctions false w.get) → solveWordCached w = true) := by
  constructor
  · intro complete w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ head last valley _
    exact (solveAssignment_complete_iff_north_endpoint_with_east_before_west.mp complete) w head last valley
  · intro complete
    apply solveAssignment_complete_iff_no_long_alternating_runs.mpr
    intro w len obs chains turns cont splice alt right nested pairs unarranged rejected count adjusted
      reduced long valley highest smaller head last before folded
    by_cases double : DoubleDescentValleyTail w ∨ DoubleDescentValleyTail (reverseWord w)
    · rcases double with double | double
      · exact double.complete reduced last false folded
      · have firstRay : w.head?.any Junction.switchWalls = true := by simp [head, Junction.switchWalls]
        have reversed := double.complete (noEqualTurnPair_reverseWord reduced)
          (reverseWord_ray_endpoints firstRay last).2 false ((flatFoldable_iff_reverseWord false w).mp folded)
        rwa [solveWordCached_reverseWord] at reversed
    · exact complete w len obs chains turns cont splice alt right nested pairs unarranged rejected
        count adjusted reduced long valley highest smaller head last before double folded

/-- Any remaining north-opening completeness case has at least four
turns and falls outside both orientations of the double-descent family. -/
theorem solveAssignment_complete_iff_excluding_three_turns_and_double_descent_valleys :
    (∀ {n : Nat} (mv : Assignment (n + 1)), FlatFoldable mv → solveAssignment mv = true) ↔
      RemainingNorthCompletenessWith (fun w =>
        ¬ (DoubleDescentValleyTail w ∨ DoubleDescentValleyTail (reverseWord w)) →
        3 < (w.filter (fun j => !j.switchWalls)).length →
        FlatFoldable (Assignment.fromJunctions false w.get) → solveWordCached w = true) := by
  constructor
  · intro complete w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ head last valley _ _
    exact (solveAssignment_complete_iff_north_endpoint_with_east_before_west.mp complete) w head last valley
  · intro complete
    apply solveAssignment_complete_iff_excluding_double_descent_valleys.mpr
    intro w len obs chains turns cont splice alt right nested pairs unarranged rejected count adjusted
      reduced long valley highest smaller head last before double folded
    by_cases few : (w.filter (fun j => !j.switchWalls)).length ≤ 3
    · exact (solveWordCached_iff_flatFoldable_of_at_most_three_turns false w few).mpr folded
    · exact complete w len obs chains turns cont splice alt right nested pairs unarranged rejected
        count adjusted reduced long valley highest smaller head last before double (Nat.lt_of_not_ge few) folded

/-- The remaining reduced completeness cases have at least five rays
and four turns, outside both double-descent valley families. -/
theorem solveAssignment_complete_iff_remaining_north_cases_with_five_rays :
    (∀ {n : Nat} (mv : Assignment (n + 1)), FlatFoldable mv → solveAssignment mv = true) ↔
      RemainingNorthCompletenessWith (fun w =>
        ¬ (DoubleDescentValleyTail w ∨ DoubleDescentValleyTail (reverseWord w)) →
        3 < (w.filter (fun j => !j.switchWalls)).length →
        4 < (w.filter Junction.switchWalls).length →
        FlatFoldable (Assignment.fromJunctions false w.get) → solveWordCached w = true) := by
  constructor
  · intro complete w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ head last valley _ _ _
    exact (solveAssignment_complete_iff_north_endpoint_with_east_before_west.mp complete) w head last valley
  · intro complete
    apply solveAssignment_complete_iff_excluding_three_turns_and_double_descent_valleys.mpr
    intro w len obs chains turns cont splice alt right nested pairs unarranged rejected count adjusted
      reduced long separated highest smaller head last before double many folded
    by_cases few : (w.filter Junction.switchWalls).length ≤ 4
    · exact solveWordCached_complete_of_reduced_four_rays few head last reduced separated before many folded
    · exact complete w len obs chains turns cont splice alt right nested pairs unarranged rejected
        count adjusted reduced long separated highest smaller head last before double many (Nat.lt_of_not_ge few) folded

/-- The remaining north-opening cases also exclude the four-turn
double descents with a verified ascent continuation. -/
theorem solveAssignment_complete_iff_remaining_north_cases_after_four_turn_patterns :
    (∀ {n : Nat} (mv : Assignment (n + 1)), FlatFoldable mv → solveAssignment mv = true) ↔
      RemainingNorthCompletenessWith (fun w =>
        ¬ (DoubleDescentValleyTail w ∨ DoubleDescentValleyTail (reverseWord w)) →
        ¬ DoubleDescentFourTurns w →
        3 < (w.filter (fun j => !j.switchWalls)).length →
        4 < (w.filter Junction.switchWalls).length →
        FlatFoldable (Assignment.fromJunctions false w.get) → solveWordCached w = true) := by
  constructor
  · intro complete w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ head last valley _ _ _ _
    exact (solveAssignment_complete_iff_north_endpoint_with_east_before_west.mp complete) w head last valley
  · intro complete
    apply solveAssignment_complete_iff_remaining_north_cases_with_five_rays.mpr
    intro w len obs chains turns cont splice alt right nested pairs unarranged rejected count adjusted
      reduced long separated highest smaller head last before double many rays folded
    by_cases shape : DoubleDescentFourTurns w
    · exact (shape.solver_correct reduced false).mpr folded
    · exact complete w len obs chains turns cont splice alt right nested pairs unarranged rejected
        count adjusted reduced long separated highest smaller head last before double shape many rays folded

/-- To place an exposed word's finish at a horizontal extreme, it
suffices to solve the reduced cases among its subwords. -/
theorem extreme_finish_of_terminal_exposure_of_subwords
    (input : List Junction)
    (finish : ∀ w : List Junction, w <+ input → TurnContraction.NoEqualTurnPair w →
      w.head?.any Junction.switchWalls = true → w.getLast?.any Junction.switchWalls = true →
      .east ∈ w → ¬ [Junction.east,Junction.west] <:+: w →
      2 < (w.filter (fun j => !j.switchWalls)).length → ¬ HasLongAlternatingRayRun w →
      w.filter (fun j => !j.switchWalls) ≠ [.west,.east,.west] →
      w.filter (fun j => !j.switchWalls) ≠ [.east,.west,.east] →
      ¬ (¬ [Junction.east,Junction.west] <+ w ∧ (w.filter (fun j => j == .east)).length = 2) →
      ¬ DoubleDescentValleyTail w →
      (∃ (first : Bool) (layout : TunnelWallOrder first w.get), layout.TerminalPageExposed) →
      ∃ (pre : List RayDiagram.Run) (last : RayDiagram.Run),
        RayDiagram.check (pre ++ [last]) = true ∧ RayDiagram.word (pre ++ [last]) = w ∧
          ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left)
    (exposed : ∃ (first : Bool) (layout : TunnelWallOrder first input.get), layout.TerminalPageExposed) :
    ∃ (pre : List RayDiagram.Run) (last : RayDiagram.Run),
      RayDiagram.check (pre ++ [last]) = true ∧ RayDiagram.word (pre ++ [last]) = input ∧
        ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left := by
  classical
  have all : ∀ w : List Junction, w <+ input →
      (∃ (first : Bool) (layout : TunnelWallOrder first w.get), layout.TerminalPageExposed) →
      ∃ (pre : List RayDiagram.Run) (last : RayDiagram.Run),
        RayDiagram.check (pre ++ [last]) = true ∧ RayDiagram.word (pre ++ [last]) = w ∧
          ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left := by
    intro w
    induction w using (measure (fun w : List Junction => w.length)).wf.induction with
    | h w ih =>
      intro sub exposed
      by_cases long : HasLongAlternatingRayRun w
      · obtain ⟨leading,trailing,ray,n,rfl,many⟩ := long
        let short := leading ++ RayDiagram.alternatingRayWord ray n ++ trailing
        have smaller : short.length <
            (leading ++ RayDiagram.alternatingRayWord ray (n+2) ++ trailing).length := by
          simp [short]
        obtain ⟨phase,layout,free⟩ := exposed
        have shortExposed := exists_terminal_page_exposed_shorten_alternating_rays phase leading trailing ray n many
          ⟨layout,free⟩
        have block (label : RayMatching.Ray) (size : Nat) :
            RayDiagram.alternatingRayWord label size <+ RayDiagram.alternatingRayWord label (size + 2) := by
          induction size generalizing label with
          | zero => exact List.nil_sublist _
          | succ k ih => exact (ih _).cons_cons _
        let part := ((block ray n).append_left leading).append_right trailing
        obtain ⟨pre,last,checked,read,extreme⟩ := ih short smaller (part.trans sub) ⟨phase,shortExposed⟩
        exact RayDiagram.exists_check_extend_alternating_rays_of_extreme_finish checked extreme
          leading trailing ray n read (by omega)
      by_cases noEast : .east ∉ w
      · obtain ⟨pre,last,checked,read,extreme⟩ :=
          RayDiagram.check_append_no_east_of_extreme_finish (past := []) (r := ⟨0,1,0,[]⟩)
            (by decide) (by simp) w noEast
        have empty : RayDiagram.word [⟨0,1,0,[]⟩] = [] := rfl
        exact ⟨pre,last,checked,by simpa only [empty,List.nil_append] using read,extreme⟩
      by_cases lastWest : w.getLast? = some .west
      · have nonempty : w ≠ [] := by
          rintro rfl
          simp at lastWest
        let short := w.dropLast
        have last : w.getLast nonempty = .west := Option.some.inj
          ((List.getLast?_eq_some_getLast nonempty).symm.trans lastWest)
        have read : short ++ [Junction.west] = w := by
          rw [← last]
          exact List.dropLast_append_getLast nonempty
        have size : short.length < w.length := by
          have len := congrArg List.length read
          simp only [List.length_append,List.length_singleton] at len
          omega
        obtain ⟨pre,last,checked,tag,extreme⟩ := ih short size
          ((read ▸ List.sublist_append_left short [Junction.west]).trans sub)
          ((terminalExposure_append_west_iff short).mp (read.symm ▸ exposed))
        obtain ⟨earlier,ending,valid,newRead,outside⟩ :=
          RayDiagram.check_append_no_east_of_extreme_finish checked extreme [Junction.west] (by decide)
        exact ⟨earlier,ending,valid,newRead.trans (tag ▸ read),outside⟩
      have hasEast : .east ∈ w := not_not.mp noEast
      have nonempty : w ≠ [] := fun nil => by simp [nil] at hasEast
      by_cases head : w.head?.any Junction.switchWalls = true
      swap
      · obtain ⟨j,tail,rfl⟩ := List.exists_cons_of_ne_nil nonempty
        have turn : j.switchWalls = false := Bool.eq_false_iff.mpr head
        have tailExposed : ∃ (phase : Bool) (layout : TunnelWallOrder phase tail.get), layout.TerminalPageExposed :=
          terminalExposure_of_suffix (u := [j]) exposed
        obtain ⟨pre,last,checked,tag,extreme⟩ := ih tail (Nat.lt_succ_self _)
          (((List.Sublist.refl tail).cons j).trans sub) tailExposed
        have kind : j = .east ∨ j = .west := by cases j <;> simp_all [Junction.switchWalls]
        rcases kind with rfl | rfl
        · obtain ⟨before,ending,valid,read,outside⟩ :=
            RayDiagram.exists_check_prepend_turn_of_extreme_finish checked true extreme
          exact ⟨before,ending,valid,tag ▸ read,outside⟩
        · obtain ⟨before,ending,valid,read,outside⟩ :=
            RayDiagram.exists_check_prepend_turn_of_extreme_finish checked false extreme
          exact ⟨before,ending,valid,tag ▸ read,outside⟩
      by_cases shape : TurnContraction.NoEqualTurnPair w
      swap
      · obtain ⟨leading,trailing,east,rfl⟩ := not_not.mp shape
        have size : (leading ++ trailing).length < (leading ++ (TurnContraction.turnPair east ++ trailing)).length := by
          simp [TurnContraction.turnPair]
        obtain ⟨pre,last,checked,read,extreme⟩ := ih (leading ++ trailing) size
          (((List.sublist_append_right (TurnContraction.turnPair east) trailing).append_left leading).trans sub)
          ((terminalExposure_turn_pair_iff leading trailing east).mp exposed)
        exact RayDiagram.exists_check_insert_turn_pair_of_extreme_finish read checked extreme east
      by_cases few : (w.filter (fun j => !j.switchWalls)).length ≤ 1
      · obtain ⟨left,right,rfl⟩ := exists_east_labels_of_at_most_one_turn w few hasEast
        have starts : left ≠ [] := by
          rintro rfl
          simp [valleyLabels,Junction.switchWalls] at head
        obtain ⟨phase,layout,free⟩ := exposed
        obtain ⟨pre,last,checked,read,extreme⟩ :=
          one_east_extreme_finish_of_terminal_exposure phase left right starts ⟨layout,free⟩
        exact ⟨pre,last,checked,read,RayDiagram.extreme_finish_strict_of_check checked extreme⟩
      by_cases two : (w.filter (fun j => !j.switchWalls)).length = 2
      · obtain ⟨a,b,turns⟩ := List.length_eq_two.mp two
        have kind (j : Junction) (mem : j ∈ [a,b]) : j = .east ∨ j = .west := by
          have turn := (List.mem_filter.mp (turns.symm ▸ mem)).2
          cases j <;> simp_all [Junction.switchWalls]
        have eastIn : .east ∈ [a,b] :=
          turns ▸ List.mem_filter.mpr ⟨hasEast,rfl⟩
        obtain ⟨left,middle,right,rfl⟩ := exists_ray_runs_of_two_turns turns
        have starts : left ≠ [] := by
          rintro rfl
          rcases kind a (by simp) with rfl | rfl <;> simp [valleyLabels,Junction.switchWalls] at head
        rcases kind a (by simp) with rfl | rfl <;> rcases kind b (by simp) with rfl | rfl
        · have marked : middle ≠ [] := by
            rintro rfl
            exact shape ⟨valleyLabels left,valleyLabels right,true,by simp [valleyLabels,List.append_assoc]⟩
          have tag : valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.east] ++ valleyLabels right =
              (valleyLabels left ++ [Junction.east]) ++ (valleyLabels middle ++ [Junction.east] ++ valleyLabels right) :=
            by simp only [List.append_assoc]
          rw [tag] at ⊢
          exact two_east_extreme_finish_of_terminal_exposure left middle right marked (tag ▸ exposed)
        · obtain ⟨phase,layout,free⟩ := exposed
          obtain ⟨pre,last,checked,read,extreme⟩ :=
            valley_extreme_finish_of_terminal_exposure phase left middle right starts ⟨layout,free⟩
          exact ⟨pre,last,checked,read,RayDiagram.extreme_finish_strict_of_check checked extreme⟩
        · obtain ⟨phase,layout,free⟩ := exposed
          exact peak_extreme_finish_of_terminal_exposure phase left middle right starts ⟨layout,free⟩
        · simp at eastIn
      by_cases westEastWest : w.filter (fun j => !j.switchWalls) = [.west,.east,.west]
      · obtain ⟨left,ascent,floor,right,rfl⟩ := exists_ray_runs_of_three_turns westEastWest
        have starts : left ≠ [] := by
          rintro rfl
          simp [valleyLabels,Junction.switchWalls,List.append_assoc] at head
        obtain ⟨phase,layout,free⟩ := exposed
        exact west_east_west_extreme_finish_of_terminal_exposure phase left ascent floor right starts
          ⟨layout,free⟩
      have lastEast := terminalExposure_not_last_east shape head exposed
      have lastRay : w.getLast?.any Junction.switchWalls = true := by
        have someLast := List.getLast?_eq_some_getLast nonempty
        cases letter : w.getLast nonempty with
        | north | south => rw [someLast,letter]; rfl
        | east => exact (lastEast (someLast.trans (congrArg some letter))).elim
        | west => exact (lastWest (someLast.trans (congrArg some letter))).elim
      have noEW := terminalExposure_not_infix_east_west shape head exposed
      by_cases eastWestEast : w.filter (fun j => !j.switchWalls) = [.east,.west,.east]
      · obtain ⟨left,middle,ascent,right,rfl⟩ := exists_ray_runs_of_three_turns eastWestEast
        have starts : left ≠ [] := by
          rintro rfl
          simp [valleyLabels,Junction.switchWalls,List.append_assoc] at head
        have hasMiddle : middle ≠ [] := by
          rintro rfl
          apply noEW
          exact ⟨valleyLabels left, valleyLabels ascent ++ Junction.east :: valleyLabels right,
            by simp [valleyLabels,List.append_assoc]⟩
        by_cases empty : ascent = []
        · subst ascent
          have same : valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west,Junction.east] ++ valleyLabels right =
              valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++ valleyLabels [] ++
                [Junction.east] ++ valleyLabels right := by simp [valleyLabels,List.append_assoc]
          rw [← same] at exposed ⊢
          obtain ⟨phase,layout,free⟩ := exposed
          exact east_west_east_unmarked_extreme_finish_of_terminal_exposure
            phase left middle right starts hasMiddle ⟨layout,free⟩
        · apply (RayDiagram.east_west_east_extreme_finish_iff_matches left middle ascent right starts).mpr
          obtain ⟨phase, layout, free⟩ := exposed
          exact east_west_east_matches_of_terminal_exposure phase left middle ascent right
            starts hasMiddle empty ⟨layout, free⟩
      by_cases leadsToDoubleDescent : ¬ [Junction.east,Junction.west] <+ w ∧ (w.filter (fun j => j == .east)).length = 2
      · exact no_valley_two_east_extreme_finish_of_terminal_exposure shape leadsToDoubleDescent.1
          leadsToDoubleDescent.2 exposed
      by_cases doubleDescentThenWest : DoubleDescentValleyTail w
      · exact doubleDescentThenWest.extreme_finish shape exposed
      exact finish w sub shape head lastRay hasEast noEW (by omega) long westEastWest eastWestEast
        leadsToDoubleDescent doubleDescentThenWest exposed
  exact all input (List.Sublist.refl _) exposed

/-- An exposed factor with at most two turns has a checked drawing
ending at a horizontal extreme, regardless of the number of rays. -/
theorem extreme_finish_of_terminal_exposure_of_at_most_two_turns
    {w : List Junction} (few : (w.filter (fun j => !j.switchWalls)).length ≤ 2)
    (exposed : ∃ (first : Bool) (layout : TunnelWallOrder first w.get), layout.TerminalPageExposed) :
    ∃ (pre : List RayDiagram.Run) (last : RayDiagram.Run),
      RayDiagram.check (pre ++ [last]) = true ∧ RayDiagram.word (pre ++ [last]) = w ∧
        ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left := by
  apply extreme_finish_of_terminal_exposure_of_subwords w _ exposed
  intro u sub _ _ _ _ _ many
  exact (many.not_ge ((sub.filter (fun j => !j.switchWalls)).length_le.trans few)).elim

/-- An exposed factor with three alternating turns also has a checked
drawing with an extreme finish. A proper reduction of its turn
sequence leaves at most two turns. -/
theorem extreme_finish_of_terminal_exposure_of_three_alternating_turns
    {w : List Junction} (turns : w.filter (fun j => !j.switchWalls) = [.west, .east, .west] ∨
      w.filter (fun j => !j.switchWalls) = [.east, .west, .east])
    (exposed : ∃ (first : Bool) (layout : TunnelWallOrder first w.get), layout.TerminalPageExposed) :
    ∃ (pre : List RayDiagram.Run) (last : RayDiagram.Run),
      RayDiagram.check (pre ++ [last]) = true ∧ RayDiagram.word (pre ++ [last]) = w ∧
        ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left := by
  apply extreme_finish_of_terminal_exposure_of_subwords w _ exposed
  intro u sub _ _ _ _ _ many _ notWEW notEWE
  have length : (w.filter (fun j => !j.switchWalls)).length = 3 := by
    rcases turns with h | h <;> rw [h] <;> rfl
  have same := (sub.filter (fun j => !j.switchWalls)).eq_of_length_le (by omega)
  rcases turns with wew | ewe
  · exact (notWEW (same.trans wew)).elim
  · exact (notEWE (same.trans ewe)).elim

/-- Turn patterns for which terminal exposure gives an extreme finish.
The double descents can have any leading west cone. -/
def TerminalExposureTurnPattern (w : List Junction) : Prop :=
  .east ∉ w ∨ (w.filter (fun j => !j.switchWalls)).length ≤ 2 ∨
    w.filter (fun j => !j.switchWalls) = [.west, .east, .west] ∨
    w.filter (fun j => !j.switchWalls) = [.east, .west, .east] ∨
    TurnContraction.NoEqualTurnPair w ∧
      ((¬ [Junction.east, Junction.west] <+ w ∧ (w.filter (fun j => j == .east)).length = 2) ∨ DoubleDescentValleyTail w)

theorem TerminalExposureTurnPattern.extreme_finish {w : List Junction}
    (shape : TerminalExposureTurnPattern w)
    (exposed : ∃ (first : Bool) (layout : TunnelWallOrder first w.get), layout.TerminalPageExposed) :
    ∃ (pre : List RayDiagram.Run) (last : RayDiagram.Run),
      RayDiagram.check (pre ++ [last]) = true ∧ RayDiagram.word (pre ++ [last]) = w ∧
        ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left := by
  rcases shape with noEast | few | wew | ewe | ⟨reduced, ⟨peak, twoEast⟩ | valley⟩
  · obtain ⟨pre, last, read, checked, _, extreme⟩ := RayDiagram.exists_of_no_east_with_extreme_finish w noEast
    exact ⟨pre, last, checked, read, RayDiagram.extreme_finish_strict_of_check checked extreme⟩
  · exact extreme_finish_of_terminal_exposure_of_at_most_two_turns few exposed
  · exact extreme_finish_of_terminal_exposure_of_three_alternating_turns (Or.inl wew) exposed
  · exact extreme_finish_of_terminal_exposure_of_three_alternating_turns (Or.inr ewe) exposed
  · exact no_valley_two_east_extreme_finish_of_terminal_exposure reduced peak twoEast exposed
  · exact valley.extreme_finish reduced exposed

/-- The factors on both sides of a split have exposed terminal walls
and turn patterns that admit extreme finishes. -/
def HasExposedSplitWithKnownTurnPatterns (w : List Junction) : Prop :=
  ∃ (u v : List Junction), w = u ++ reverseWord v ∧
    ∀ factor ∈ [u, v], TerminalExposureTurnPattern factor ∧
      ∃ (phase : Bool) (layout : TunnelWallOrder phase factor.get), layout.TerminalPageExposed

/-- Exposed factors that admit extreme finishes can meet across a word
whose west turns precede its east turns. -/
def HasExposedPeakSplice (w : List Junction) : Prop :=
  ∃ (u middle v : List Junction), w = (u ++ middle) ++ reverseWord v ∧ ¬ [Junction.east, Junction.west] <+ middle ∧
    ∀ factor ∈ [u, v], TerminalExposureTurnPattern factor ∧
      ∃ (phase : Bool) (layout : TunnelWallOrder phase factor.get), layout.TerminalPageExposed

theorem HasExposedSplitWithKnownTurnPatterns.toPeakSplice {w : List Junction}
    (split : HasExposedSplitWithKnownTurnPatterns w) : HasExposedPeakSplice w := by
  obtain ⟨u, v, read, factors⟩ := split
  exact ⟨u, [], v, by simpa using read, by simp, factors⟩

theorem HasExposedPeakSplice.accepted {w : List Junction}
    (splice : HasExposedPeakSplice w) : solveWordCached w = true := by
  obtain ⟨u, middle, v, rfl, peak, factors⟩ := splice
  obtain ⟨shapeU, exposedU⟩ := factors u (by simp)
  obtain ⟨shapeV, exposedV⟩ := factors v (by simp)
  obtain ⟨pre, a, checkedA, readA, outsideA⟩ := shapeU.extreme_finish exposedU
  obtain ⟨post, b, checkedB, readB, outsideB⟩ := shapeV.extreme_finish exposedV
  obtain ⟨up, down, rfl, noEast, noWest⟩ := split_west_then_east peak
  have weak {earlier : List RayDiagram.Run} {last : RayDiagram.Run}
      (outside : ∀ s ∈ earlier, if last.forward then s.right < last.finish else last.finish < s.left)
      (s : RayDiagram.Run) (mem : s ∈ earlier) :
      if last.forward then s.right ≤ last.finish else last.finish ≤ s.left := by
    have strict := outside s mem
    cases dir : last.forward <;> simp only [dir, Bool.false_eq_true, ↓reduceIte] at strict ⊢ <;> exact strict.le
  obtain ⟨runs, checked, read⟩ := RayDiagram.exists_check_splice_extreme_finishes_with_suffixes
    checkedA checkedB (weak outsideA) (weak outsideB) up (reverseWord down) noEast
    (no_east_in_reverseWord noWest)
  exact (AcceptedGap.solveWordCached_iff_diagram _).mpr ⟨runs, by
    simpa only [readA, readB, reverseWord_reverseWord, List.append_assoc] using read, checked⟩

theorem HasExposedSplitWithKnownTurnPatterns.accepted {w : List Junction}
    (split : HasExposedSplitWithKnownTurnPatterns w) : solveWordCached w = true :=
  split.toPeakSplice.accepted

/-- Rays and west turns, and bridges with opposite extreme ends, can
be composed in any order while preserving an extreme finish. -/
inductive ExtremeFinishContinuation : List Junction → Prop
  | noEast {w} : .east ∉ w → ExtremeFinishContinuation w
  | bridge {w} : RayDiagram.HasExtremeBridge w → ExtremeFinishContinuation w
  | append {u v} : ExtremeFinishContinuation u → ExtremeFinishContinuation v →
      ExtremeFinishContinuation (u ++ v)

open RayDiagram in
theorem ExtremeFinishContinuation.extend {w : List Junction} (continuation : ExtremeFinishContinuation w)
    {pre : List Run} {last : Run} (checked : check (pre ++ [last]) = true)
    (outside : ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left) :
    ∃ (before : List RayDiagram.Run) (ending : RayDiagram.Run), check (before ++ [ending]) = true ∧
      word (before ++ [ending]) = word (pre ++ [last]) ++ w ∧
      ∀ s ∈ before, if ending.forward then s.right < ending.finish else ending.finish < s.left := by
  induction continuation generalizing pre last with
  | @noEast w noEast => exact check_append_no_east_of_extreme_finish checked outside w noEast
  | bridge bridge => exact bridge.extend_finish checked outside
  | append _ _ ihU ihV =>
    obtain ⟨before, ending, valid, read, extreme⟩ := ihU checked outside
    obtain ⟨before, ending, good, tag, bound⟩ := ihV valid extreme
    exact ⟨before, ending, good, by rw [tag, read, List.append_assoc], bound⟩

/-- Two factors can continue towards a common cut while keeping
extreme finishes, then join at the cut. -/
def HasExtremeBridgeSplice (w : List Junction) : Prop :=
  ∃ (u up down v : List Junction), w = u ++ up ++ reverseWord down ++ reverseWord v ∧
    ExtremeFinishContinuation up ∧ ExtremeFinishContinuation down ∧
    ∀ factor ∈ [u, v], ∃ (pre : List RayDiagram.Run) (last : RayDiagram.Run),
      RayDiagram.check (pre ++ [last]) = true ∧ RayDiagram.word (pre ++ [last]) = factor ∧
        ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left

theorem HasExtremeBridgeSplice.of_exposed_factors {u up down v : List Junction}
    (fromLeft : ExtremeFinishContinuation up) (fromRight : ExtremeFinishContinuation down)
    (factors : ∀ factor ∈ [u, v], TerminalExposureTurnPattern factor ∧
      ∃ (phase : Bool) (layout : TunnelWallOrder phase factor.get), layout.TerminalPageExposed) :
    HasExtremeBridgeSplice (u ++ up ++ reverseWord down ++ reverseWord v) := by
  refine ⟨u, up, down, v, rfl, fromLeft, fromRight, ?_⟩
  intro factor mem
  exact (factors factor mem).1.extreme_finish (factors factor mem).2

theorem HasExposedPeakSplice.toBridgeSplice {w : List Junction}
    (splice : HasExposedPeakSplice w) : HasExtremeBridgeSplice w := by
  obtain ⟨u, middle, v, read, peak, factors⟩ := splice
  obtain ⟨up, down, rfl, noEast, noWest⟩ := split_west_then_east peak
  have split := HasExtremeBridgeSplice.of_exposed_factors
    (u := u) (v := v) (.noEast noEast) (.noEast (no_east_in_reverseWord noWest)) factors
  rw [read]
  simpa only [reverseWord_reverseWord, List.append_assoc] using split

/-- The two factors have checked drawings whose joining runs can
extend toward a common cut without entering higher runs. -/
def HasClearFinishSplice (w : List Junction) : Prop :=
  ∃ (u v : List Junction), w = u ++ reverseWord v ∧ RayDiagram.HasClearFinish u ∧ RayDiagram.HasClearFinish v

open RayDiagram in
theorem HasClearFinishSplice.accepted {w : List Junction}
    (splice : HasClearFinishSplice w) : solveWordCached w = true := by
  obtain ⟨u, v, rfl, ⟨pre, a, validA, readA, clearA⟩, ⟨post, b, validB, readB, clearB⟩⟩ := splice
  obtain ⟨runs, checked, read⟩ := exists_check_splice_at_clear_finish validA validB clearA clearB
  exact (AcceptedGap.solveWordCached_iff_diagram _).mpr
    ⟨runs, by simpa only [readA, readB] using read, checked⟩

open RayDiagram in
theorem HasExtremeBridgeSplice.toClearFinishSplice {w : List Junction}
    (splice : HasExtremeBridgeSplice w) : HasClearFinishSplice w := by
  obtain ⟨u, up, down, v, rfl, fromLeft, fromRight, factors⟩ := splice
  obtain ⟨pre, a, checkedA, readA, outsideA⟩ := factors u (by simp)
  obtain ⟨post, b, checkedB, readB, outsideB⟩ := factors v (by simp)
  obtain ⟨before, last, valid, read, outside⟩ := fromLeft.extend checkedA outsideA
  obtain ⟨after, final, good, tag, extreme⟩ := fromRight.extend checkedB outsideB
  refine ⟨u ++ up, v ++ down, by simp [reverseWord_append, List.append_assoc],
    ⟨before, last, valid, read.trans (by rw [readA]), ClearFinish.of_strict_extreme outside⟩,
    ⟨after, final, good, tag.trans (by rw [readB]), ClearFinish.of_strict_extreme extreme⟩⟩

open RayDiagram in
/-- The clearance certificate can also be converted to two extreme finishes.
Joining an empty word extends each finish past its earlier runs. -/
theorem hasClearFinishSplice_iff_extremeBridgeSplice {w : List Junction} : HasClearFinishSplice w ↔ HasExtremeBridgeSplice w := by
  refine ⟨?_, HasExtremeBridgeSplice.toClearFinishSplice⟩
  rintro ⟨u,v, read, left, right⟩
  refine ⟨u, [], [], v, by simpa [reverseWord] using read, .noEast (by simp), .noEast (by simp), ?_⟩
  have piece (factor : List Junction) (clear : HasClearFinish factor) :
      ∃ (pre : List RayDiagram.Run) (last : RayDiagram.Run), check (pre ++ [last]) = true ∧ word (pre ++ [last]) = factor ∧
        ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left := by
    obtain ⟨pre,last,valid,read,bound⟩ := clear
    let idRun : Run := ⟨0,1,0,[]⟩
    have bridge : HasExtremeBridge [] :=
      ⟨idRun,idRun,[],[],rfl,by decide,by decide,by decide,by simp,by simp⟩
    obtain ⟨before, ending, joined, spelling, extreme⟩ := bridge.extend_clear_finish valid bound
    exact ⟨before, ending, joined, by simpa only [List.append_nil, read] using spelling, extreme⟩
  intro factor mem
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl
  · exact piece _ left
  · exact piece _ right

theorem HasExtremeBridgeSplice.accepted {w : List Junction}
    (splice : HasExtremeBridgeSplice w) : solveWordCached w = true :=
  splice.toClearFinishSplice.accepted

theorem HasExposedPeakSplice.flatFoldable {w : List Junction}
    (splice : HasExposedPeakSplice w) (first : Bool) : FlatFoldable (Assignment.fromJunctions first w.get) := by
  obtain ⟨u, middle, v, rfl, peak, factors⟩ := splice
  obtain ⟨_, left⟩ := factors u (by simp)
  obtain ⟨_, right⟩ := factors v (by simp)
  obtain ⟨leftPhase, left⟩ := left
  obtain ⟨rightPhase, right⟩ := right
  exact (HasTerminalExposureSplit.of_exposed_peak left right peak).flatFoldable first

/-- The boundary turns of the bridge can certify both exposures directly
in the original wall order. -/
theorem HasExposedPeakSplice.of_enclosing_turns {u middle v : List Junction} {first : Bool}
    (shapeU : TerminalExposureTurnPattern u) (shapeV : TerminalExposureTurnPattern v)
    (peak : ¬ [Junction.east, Junction.west] <+ (Junction.west :: middle ++ [Junction.east])) :
    let w := u ++ Junction.west :: (middle ++ Junction.east :: reverseWord v)
    ∀ layout : TunnelWallOrder first w.get,
      (∀ q : Fin (w.length + 1), q.val ≤ u.length →
        InsideTunnel (wallInterval layout.wallRank q)
          (wallInterval layout.wallRank ⟨u.length + 1, by simp [w]⟩)) →
      (∀ q : Fin (w.length + 1), u.length + middle.length + 2 ≤ q.val →
        InsideTunnel (wallInterval layout.wallRank q)
          (wallInterval layout.wallRank ⟨u.length + middle.length + 1, by simp [w]⟩)) →
      HasExposedPeakSplice w := by
  intro w layout left right
  obtain ⟨exposedU, exposedV⟩ := layout.exists_exposed_prefixes_of_enclosing_turns left right
  refine ⟨u, Junction.west :: middle ++ [Junction.east], v, ?_, peak, ?_⟩
  · simp only [w, List.append_assoc, List.cons_append, List.nil_append]
  · intro factor mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨shapeU, first, exposedU⟩
    · exact ⟨shapeV, exposedV⟩

/-- Completeness follows from exposed splits of reduced ray-ended
valleys and extreme finishes of reduced exposed factors with ray endpoints.
The construction handles all exposed words with at most two turns
and both types of exposed three-turn words with alternating turns.
It also handles double descents with a leading west cone and at most
one west turn after the descent. -/
theorem solveAssignment_complete_of_reduced_exposure
    (split : ∀ w : List Junction, TurnContraction.NoEqualTurnPair w →
      w.head?.any Junction.switchWalls = true → w.getLast?.any Junction.switchWalls = true →
      [Junction.east,Junction.west] <+ w → ¬ [Junction.east,Junction.west] <:+: w →
      2 < (w.filter (fun j => !j.switchWalls)).length → ¬ HasLongAlternatingRayRun w →
      ¬ (ArrangedValleyContinuation w ∨ ArrangedValleySplice w ∨ ArrangedNestedValleyPrefix w ∨
        ArrangedRightValleyPrefix w ∨ AlternatingThreeTurnValley w) →
      FlatFoldable (Assignment.fromJunctions false w.get) → HasTerminalExposureSplit w)
    (finish : ∀ w : List Junction, TurnContraction.NoEqualTurnPair w →
      w.head?.any Junction.switchWalls = true → w.getLast?.any Junction.switchWalls = true →
      .east ∈ w → ¬ [Junction.east,Junction.west] <:+: w →
      2 < (w.filter (fun j => !j.switchWalls)).length → ¬ HasLongAlternatingRayRun w →
      w.filter (fun j => !j.switchWalls) ≠ [.west,.east,.west] →
      w.filter (fun j => !j.switchWalls) ≠ [.east,.west,.east] →
      ¬ (¬ [Junction.east,Junction.west] <+ w ∧ (w.filter (fun j => j == .east)).length = 2) →
      ¬ DoubleDescentValleyTail w →
      (∃ (first : Bool) (layout : TunnelWallOrder first w.get), layout.TerminalPageExposed) →
      ∃ (pre : List RayDiagram.Run) (last : RayDiagram.Run),
        RayDiagram.check (pre ++ [last]) = true ∧ RayDiagram.word (pre ++ [last]) = w ∧
          ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left) :
    ∀ {n : Nat} (mv : Assignment (n + 1)), FlatFoldable mv → solveAssignment mv = true := by
  apply solveAssignment_complete_of_terminal_exposure_splits
    (flatFoldable_hasTerminalExposureSplit_iff_reduced_valleys.mpr split)
  intro w first exposed
  obtain ⟨pre,last,checked,read,outside⟩ :=
    extreme_finish_of_terminal_exposure_of_subwords w (fun u _ => finish u) ⟨first,exposed⟩
  refine ⟨pre,last,checked,read,fun s sm => ?_⟩
  have h := outside s sm
  cases dir : last.forward <;> simp only [dir, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> exact h.le

/-- It suffices to construct drawings of stacks with a final west turn
enclosing every tunnel, provided plain static folds have exposed splits. -/
theorem solveAssignment_complete_of_exposed_splits_and_spanning_west_layouts
    (splits : ∀ w : List Junction, FlatFoldable (Assignment.fromJunctions false w.get) →
      HasTerminalExposureSplit w)
    (drawCap : ∀ (w : List Junction) (first : Bool),
      (∃ layout : TunnelWallOrder first (w ++ [Junction.west]).get,
        ∀ p ≠ Fin.last (w ++ [Junction.west]).length,
          InsideTunnel (wallInterval layout.wallRank p)
            (wallInterval layout.wallRank (Fin.last (w ++ [Junction.west]).length))) →
      ∃ (pre : List RayDiagram.Run) (cap : RayDiagram.Run),
        RayDiagram.check (pre ++ [cap]) = true ∧ RayDiagram.word (pre ++ [cap]) = w ++ [Junction.west] ∧
          cap.marks = [] ∧ ∀ s ∈ pre, s.height < cap.height ∧ cap.left ≤ s.left ∧ s.right ≤ cap.right) :
    ∀ {n : Nat} (mv : Assignment (n + 1)), FlatFoldable mv → solveAssignment mv = true := by
  apply solveAssignment_complete_of_terminal_exposure_splits splits
  intro w first exposed
  have cap := (exists_layout_spanning_west_finish_iff first w).mpr exposed
  obtain ⟨pre,last,valid,read,extreme⟩ :=
    (RayDiagram.exists_check_spanning_west_finish_iff w).mp (drawCap w first cap)
  refine ⟨pre,last,valid,read,fun s mem => ?_⟩
  have h := extreme s mem
  cases dir : last.forward <;> simp [dir] at h ⊢ <;> exact h.le

/-- Soundness follows from the corresponding diagram decomposition
and static realizability of drawings with spanning west caps. -/
theorem solveAssignment_sound_of_extreme_splits_and_spanning_west_layouts
    (splits : ∀ w : List Junction, solveWordCached w = true →
      ∃ u v : List Junction, w = u ++ reverseWord v ∧
        ∀ factor ∈ [u,v], ∃ (pre : List RayDiagram.Run) (last : RayDiagram.Run),
          RayDiagram.check (pre ++ [last]) = true ∧ RayDiagram.word (pre ++ [last]) = factor ∧
            ∀ s ∈ pre, if last.forward then s.right < last.finish else last.finish < s.left)
    (foldCap : ∀ w : List Junction,
      (∃ (pre : List RayDiagram.Run) (cap : RayDiagram.Run),
        RayDiagram.check (pre ++ [cap]) = true ∧ RayDiagram.word (pre ++ [cap]) = w ++ [Junction.west] ∧
          cap.marks = [] ∧ ∀ s ∈ pre, s.height < cap.height ∧ cap.left ≤ s.left ∧ s.right ≤ cap.right) →
      ∃ layout : TunnelWallOrder false (w ++ [Junction.west]).get,
        ∀ p ≠ Fin.last (w ++ [Junction.west]).length,
          InsideTunnel (wallInterval layout.wallRank p)
            (wallInterval layout.wallRank (Fin.last (w ++ [Junction.west]).length))) :
    ∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true → FlatFoldable mv := by
  apply solveAssignment_sound_iff_word.mpr
  intro w accepted
  obtain ⟨u,v,read,extreme⟩ := splits w accepted
  have expose (factor : List Junction) (mem : factor ∈ [u,v]) :
      ∃ layout : TunnelWallOrder false factor.get, layout.TerminalPageExposed :=
    (exists_layout_spanning_west_finish_iff false factor).mp
      (foldCap factor ((RayDiagram.exists_check_spanning_west_finish_iff factor).mpr (extreme factor mem)))
  exact HasTerminalExposureSplit.flatFoldable
    ⟨u,v,false,false,read,expose u (by simp),expose v (by simp)⟩ false

/-- The joint ceiling induction discharges soundness once its two
component obligations hold. Only the residual north cases are needed
for completeness. -/
theorem solveAssignment_correct_of_remaining_ceiling_cases
    (orders : ∀ w, RemainingOrdersWithSpanSides w)
    (spans : ∀ w, RemainingSpanSides w)
    (complete : RemainingNorthCompleteness)
    {n : Nat} (mv : Assignment (n + 1)) :
    solveAssignment mv = true ↔ FlatFoldable mv :=
  ⟨solveAssignment_sound_of_remaining_ceiling_cases orders spans mv,
    solveAssignment_complete_iff_no_long_alternating_runs.mpr complete mv⟩

/-- Correctness follows from the remaining wall orders, the visible
phases of lower components without sufficient anchors, and the north
completeness cases outside the double-descent valley family. -/
theorem solveAssignment_correct_of_remaining_orders_lower_phases_and_north_cases
    (orders : ∀ w, RemainingOrdersWithSpanSides w)
    (phases : ∀ w, RemainingLowerVisiblePhases w)
    (complete : RemainingNorthCompletenessWith (fun w =>
      ¬ (DoubleDescentValleyTail w ∨ DoubleDescentValleyTail (reverseWord w)) →
      FlatFoldable (Assignment.fromJunctions false w.get) → solveWordCached w = true))
    {n : Nat} (mv : Assignment (n + 1)) :
    solveAssignment mv = true ↔ FlatFoldable mv :=
  ⟨solveAssignment_sound_of_remaining_orders_and_lower_visible_phases orders phases mv,
    solveAssignment_complete_iff_excluding_double_descent_valleys.mpr complete mv⟩

/-- The paired ceiling induction and the reduced north-opening
completeness cases suffice for correctness of the cached solver. -/
theorem solveAssignment_correct_of_highest_gaps_after_paired_caps
    (orders : RemainingHighestGapOrdersAfterPairedCaps)
    (complete : RemainingNorthCompletenessWith (fun w =>
      ¬ (DoubleDescentValleyTail w ∨ DoubleDescentValleyTail (reverseWord w)) →
      ¬ DoubleDescentFourTurns w →
      3 < (w.filter (fun j => !j.switchWalls)).length →
      4 < (w.filter Junction.switchWalls).length →
      FlatFoldable (Assignment.fromJunctions false w.get) → solveWordCached w = true))
    {n : Nat} (mv : Assignment (n + 1)) :
    solveAssignment mv = true ↔ FlatFoldable mv :=
  ⟨solveAssignment_sound_of_compatible_drawing_orders
      (compatibleDrawingOrders_of_remaining_highest_gaps_after_paired_caps orders) mv,
    solveAssignment_complete_iff_remaining_north_cases_after_four_turn_patterns.mpr complete mv⟩

/-- The remaining ceiling wall orders and north-opening completeness
cases with at least four turns suffice for correctness of the cached solver. -/
theorem solveAssignment_correct_of_remaining_orders_and_north_cases
    (orders : ∀ w, RemainingOrdersWithSpanSides w)
    (complete : RemainingNorthCompletenessWith (fun w =>
      ¬ (DoubleDescentValleyTail w ∨ DoubleDescentValleyTail (reverseWord w)) →
      3 < (w.filter (fun j => !j.switchWalls)).length →
      FlatFoldable (Assignment.fromJunctions false w.get) → solveWordCached w = true))
    {n : Nat} (mv : Assignment (n + 1)) :
    solveAssignment mv = true ↔ FlatFoldable mv :=
  ⟨solveAssignment_sound_of_remaining_orders orders mv,
    solveAssignment_complete_iff_excluding_three_turns_and_double_descent_valleys.mpr complete mv⟩

private theorem solveAssignment_sound_of_surviving_words
    (fold : ∀ w, 7 < w.length → 3 < (w.filter (fun j => !j.switchWalls)).length →
      TurnContraction.NoEqualTurnPair w → ¬ HasLongAlternatingRayRun w →
      ¬ PrunableTerminalTurn w → [Junction.east, Junction.west] <+ w →
      solveWordCached w = true → FlatFoldable (Assignment.fromJunctions false w.get)) :
    ∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true → FlatFoldable mv := by
  apply solveAssignment_sound_iff_word.mpr
  intro w
  induction w using (measure (fun w : List Junction => w.length)).wf.induction with
  | h w ih =>
    intro accepted
    by_cases small : w.length ≤ 7
    · exact (solveWordCached_iff_flatFoldable_of_length_le_seven w small).mp accepted
    by_cases few : (w.filter (fun j => !j.switchWalls)).length ≤ 3
    · exact (solveWordCached_iff_flatFoldable_of_at_most_three_turns false w few).mp accepted
    by_cases prune : PrunableTerminalTurn w
    · obtain ⟨short, smaller, solver, stack⟩ := prune.exists_shorter false
      exact stack (ih short smaller solver)
    by_cases valley : [Junction.east, Junction.west] <+ w
    swap
    · exact (solveWordCached_iff_flatFoldable_of_no_east_before_west false valley).mp accepted
    by_cases reduced : TurnContraction.NoEqualTurnPair w
    · by_cases long : HasLongAlternatingRayRun w
      · obtain ⟨short, smaller, solver, stack⟩ := long.exists_shorter_equivalent false
        exact stack.mpr (ih short smaller (solver.mp accepted))
      · exact fold w (Nat.lt_of_not_ge small) (Nat.lt_of_not_ge few) reduced long prune valley accepted
    · obtain ⟨leading, trailing, east, rfl⟩ := not_not.mp reduced
      have smaller : (leading ++ trailing).length <
          (leading ++ (if east then Junction.east else .west) ::
            (if east then Junction.east else .west) :: trailing).length := by simp
      exact (TurnContraction.flatFoldable_turn_pair_iff false leading trailing east).mpr
        (ih _ smaller ((solveWordCached_turn_pair_iff leading trailing east).mp accepted))

/-- The soundness induction only needs maximal component orders for
words that survive turn and ray contraction, terminal pruning, and
the known few-turn and no-valley cases. The witness drawing only
needs exposed interfaces at its maximal components. -/
theorem solveAssignment_sound_of_reduced_maximal_sublevels
    (drawings : ∀ w, 7 < w.length → 3 < (w.filter (fun j => !j.switchWalls)).length →
      TurnContraction.NoEqualTurnPair w → ¬ HasLongAlternatingRayRun w →
      ¬ PrunableTerminalTurn w → [Junction.east, Junction.west] <+ w →
      solveWordCached w = true → HasMaximalSublevelOrderDrawing w) :
    ∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true → FlatFoldable mv := by
  apply solveAssignment_sound_of_surviving_words
  intro w length turns reduced long prune valley accepted
  obtain ⟨x, height, order, injective, stations, valid, orders⟩ :=
    drawings w length turns reduced long prune valley accepted
  exact flatFoldable_of_maximal_sublevel_orders order injective stations valid orders

/-- A checked drawing that can be split into two strictly shorter
drawings by a line crossing just one gap. -/
def HasInteriorCeilingCutDrawing (w : List Junction) : Prop :=
  ∃ (x : WordPoint w → Nat) (height : RunIndex w → Nat),
    RayDiagram.WordDrawingOrder x height ∧ Function.Injective height ∧
    RayDiagram.check (RayDiagram.drawWord x height) = true ∧
    ∃ g : Gap w, 0 < g.val ∧ g.val < w.length ∧ Nonempty (CeilingCut x g)

/-- Use an interior cut whenever one can be drawn. The two clipped
factors only require compatible orders at their extreme endpoints.
The remaining maximal-order obligation is for words admitting no
such cut. -/
theorem solveAssignment_sound_of_extreme_orders_and_uncut_maximal_sublevels
    (extreme : ∀ w, ExtremeEndpointOrders w)
    (remaining : ∀ w, 7 < w.length → 3 < (w.filter (fun j => !j.switchWalls)).length →
      TurnContraction.NoEqualTurnPair w → ¬ HasLongAlternatingRayRun w →
      ¬ PrunableTerminalTurn w → [Junction.east, Junction.west] <+ w →
      solveWordCached w = true → ¬ HasInteriorCeilingCutDrawing w → HasMaximalSublevelOrderDrawing w) :
    ∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true → FlatFoldable mv := by
  apply solveAssignment_sound_of_surviving_words
  intro w length turns reduced long prune valley accepted
  by_cases split : HasInteriorCeilingCutDrawing w
  · obtain ⟨_, _, order, injective, checked, _, before, after, ⟨cut⟩⟩ := split
    obtain ⟨layout, _⟩ := cut.exists_layout_of_shorter_extreme_orders (first := false)
      order injective checked before after (fun short _ => extreme short)
    exact (flatFoldable_iff_tunnelWallOrder false w.get).mpr ⟨layout⟩
  · obtain ⟨x, height, order, injective, stations, valid, orders⟩ :=
      remaining w length turns reduced long prune valley accepted split
    exact flatFoldable_of_maximal_sublevel_orders order injective stations valid orders

/-- Correctness reduces to maximal orders for the surviving soundness
cases and the remaining north-opening static folds. -/
theorem solveAssignment_correct_of_reduced_maximal_sublevels_and_north_cases
    (drawings : ∀ w, 7 < w.length → 3 < (w.filter (fun j => !j.switchWalls)).length →
      TurnContraction.NoEqualTurnPair w → ¬ HasLongAlternatingRayRun w →
      ¬ PrunableTerminalTurn w → [Junction.east, Junction.west] <+ w →
      solveWordCached w = true → HasMaximalSublevelOrderDrawing w)
    (complete : RemainingNorthCompletenessWith (fun w =>
      ¬ (DoubleDescentValleyTail w ∨ DoubleDescentValleyTail (reverseWord w)) →
      3 < (w.filter (fun j => !j.switchWalls)).length →
      FlatFoldable (Assignment.fromJunctions false w.get) → solveWordCached w = true))
    {n : Nat} (mv : Assignment (n + 1)) : solveAssignment mv = true ↔ FlatFoldable mv :=
  ⟨solveAssignment_sound_of_reduced_maximal_sublevels drawings mv,
    solveAssignment_complete_iff_excluding_three_turns_and_double_descent_valleys.mpr complete mv⟩

/-- Maximal sublevel orders for accepted drawings and the remaining
north-opening cases suffice for correctness. -/
theorem solveAssignment_correct_of_maximal_sublevels_and_north_cases
    (drawings : ∀ w, solveWordCached w = true → HasMaximalSublevelOrderDrawing w)
    (complete : RemainingNorthCompletenessWith (fun w =>
      ¬ (DoubleDescentValleyTail w ∨ DoubleDescentValleyTail (reverseWord w)) →
      3 < (w.filter (fun j => !j.switchWalls)).length →
      FlatFoldable (Assignment.fromJunctions false w.get) → solveWordCached w = true))
    {n : Nat} (mv : Assignment (n + 1)) :
    solveAssignment mv = true ↔ FlatFoldable mv :=
  ⟨solveAssignment_sound_of_maximal_sublevel_orders drawings mv,
    solveAssignment_complete_iff_excluding_three_turns_and_double_descent_valleys.mpr complete mv⟩

/-- Full correctness reduces to correctness on words with no equal
triple turn. Both cached acceptance and static foldability survive
contraction and reinsertion. -/
theorem solveAssignment_correct_iff_reduced :
    (∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true ↔ FlatFoldable mv) ↔
      ∀ w : List Junction, TurnContraction.IsReduced w →
        (solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions false w.get)) := by
  rw [solveAssignment_correct_iff_reduced_and_isolation]
  exact ⟨And.left, fun reduced => ⟨reduced, fun _ => hasIsolatedTurnChain_of_accepted_of_not_reduced⟩⟩

/-- Full correctness reduces to words without adjacent EE or WW. -/
theorem solveAssignment_correct_iff_no_equal_turn_pairs :
    (∀ {n : Nat} (mv : Assignment (n + 1)), solveAssignment mv = true ↔ FlatFoldable mv) ↔
      ∀ w : List Junction, TurnContraction.NoEqualTurnPair w →
        (solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions false w.get)) := by
  rw [solveAssignment_correct_iff_reduced]
  refine ⟨fun correct w reduced => correct w reduced.isReduced,?_⟩
  intro correct
  suffices all : ∀ w : List Junction,
      solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions false w.get) from fun w _ => all w
  intro w
  induction w using (measure (fun w : List Junction => w.length)).wf.induction with
  | h w ih =>
    by_cases reduced : TurnContraction.NoEqualTurnPair w
    · exact correct w reduced
    · obtain ⟨leading,trailing,east,rfl⟩ := not_not.mp reduced
      have smaller : (leading ++ trailing).length <
          (leading ++ (if east then Junction.east else .west) ::
            (if east then Junction.east else .west) :: trailing).length := by simp
      rw [solveWordCached_turn_pair_iff, TurnContraction.flatFoldable_turn_pair_iff]
      exact ih _ smaller

end MapFolding.GluingCandidate
