import MapFolding.CorrectnessReduction
import MapFolding.AlternatingFourTurnValley
import MapFolding.SixRayManyTurnCertificates
import MapFolding.SixRayManyTurnFactors
import MapFolding.TripleDescentStaticProjection
import MapFolding.TripleDescentContraction
import MapFolding.ReflectedDescent
import MapFolding.NestedFloorDescent
import MapFolding.RayPairInsertion

/-! Reduce the five- and six-ray completeness cases to finite, checked classifications. -/

namespace MapFolding.GluingCandidate

open List

private def turnBlock (i : Fin 4) : List Junction := ![[], [.east], [.west], [.west, .east]] i

private def rayLabel (north : Bool) : Junction := if north then .north else .south

private def afterRays (blocks : List (Fin 4 × Bool)) : List Junction :=
  blocks.flatMap fun (turns, north) => turnBlock turns ++ [rayLabel north]

private theorem rayLabel_surjective {j : Junction} (ray : j.switchWalls = true) :
    ∃ b, rayLabel b = j := by
  cases j
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩
  · cases ray
  · cases ray

private theorem not_equal_turn_infix {w : List Junction} (reduced : TurnContraction.NoEqualTurnPair w)
    (east : Bool) : ¬ [if east then .east else .west, if east then .east else .west] <:+: w := by
  rintro ⟨pre, post, read⟩
  exact reduced ⟨pre, post, east, by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using read.symm⟩

/-- Between successive rays the only possible nonempty turn blocks are
E, W, and WE. -/
private theorem turnBlock_of_factor {b w : List Junction} (part : b <:+: w)
    (turns : ∀ j ∈ b, j.switchWalls = false) (reduced : TurnContraction.NoEqualTurnPair w)
    (separated : ¬ [.east, .west] <:+: w) : ∃ k, turnBlock k = b := by
  have kind (j : Junction) (turn : j.switchWalls = false) : j = .east ∨ j = .west := by
    cases j <;> simp_all [Junction.switchWalls]
  have pair {j k : Junction} (jTurn : j.switchWalls = false) (kTurn : k.switchWalls = false)
      (inBlock : [j,k] <:+: b) : j = .west ∧ k = .east := by
    have present := inBlock.trans part
    rcases kind j jTurn with rfl | rfl <;> rcases kind k kTurn with rfl | rfl
    · exact (not_equal_turn_infix reduced true present).elim
    · exact (separated present).elim
    · exact ⟨rfl, rfl⟩
    · exact (not_equal_turn_infix reduced false present).elim
  rcases b with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩
  · exact ⟨0, rfl⟩
  · rcases kind a (turns a (by simp)) with rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · obtain ⟨rfl,rfl⟩ := pair (turns a (by simp)) (turns b (by simp)) (List.infix_refl _)
    exact ⟨3, rfl⟩
  · have first := pair (turns a (by simp)) (turns b (by simp)) ⟨[], c :: tail, rfl⟩
    have next := pair (turns b (by simp)) (turns c (by simp)) ⟨[a], tail, rfl⟩
    exact (Junction.noConfusion (first.2.symm.trans next.1))

private theorem split_next_ray (w : List Junction) (last : w.getLast?.any Junction.switchWalls = true) :
    ∃ block j tail, w = block ++ j :: tail ∧ j.switchWalls = true ∧
      ∀ k ∈ block, k.switchWalls = false := by
  induction w with
  | nil => contradiction
  | cons j tail ih =>
    cases ray : j.switchWalls
    · cases tail with
      | nil => simp [ray] at last
      | cons next rest =>
        obtain ⟨block, k, suffix, read, rayK, turns⟩ := ih (by simpa using last)
        refine ⟨j :: block, k, suffix, by rw [read]; rfl, rayK, ?_⟩
        intro p mem
        rcases List.mem_cons.mp mem with rfl | more
        · exact ray
        · exact turns p more
    · exact ⟨[], j, tail, rfl, ray, by simp⟩

/-- A ray-ended suffix is determined by one turn block and one label per ray. -/
private theorem exists_afterRays (w : List Junction)
    (last : w ≠ [] → w.getLast?.any Junction.switchWalls = true)
    (blocks : ∀ b, b <:+: w → (∀ j ∈ b, j.switchWalls = false) → ∃ k, turnBlock k = b) :
    ∃ pieces, afterRays pieces = w ∧ pieces.length = (w.filter Junction.switchWalls).length := by
  induction w using (measure (fun w : List Junction => w.length)).wf.induction with
  | h w ih =>
    by_cases empty : w = []
    · subst w
      exact ⟨[], rfl, rfl⟩
    obtain ⟨block, j, tail, read, tag, pure⟩ := split_next_ray w (last empty)
    obtain ⟨a, turns⟩ := blocks block ⟨[], j :: tail, by simp [read]⟩ pure
    obtain ⟨b, rb⟩ := rayLabel_surjective tag
    have shorter : tail.length < w.length := by rw [read]; simp; omega
    have lastTail (ne : tail ≠ []) : tail.getLast?.any Junction.switchWalls = true := by
      have old := last empty
      rw [read, ← List.singleton_append, ← List.append_assoc,
        List.getLast?_append_of_ne_nil _ ne] at old
      exact old
    obtain ⟨pieces, spells, number⟩ := ih tail shorter lastTail (fun u part kinds =>
      blocks u (part.trans ⟨block ++ [j], [], by simp [read, List.append_assoc]⟩) kinds)
    have zero : block.filter Junction.switchWalls = [] := List.filter_eq_nil_iff.mpr
      (fun k km => Bool.eq_false_iff.mp (pure k km))
    refine ⟨(a,b) :: pieces, ?_, ?_⟩
    · simp [afterRays, turns, rb, show pieces.flatMap _ = tail from spells, read]
    · simp [read, List.filter_append, zero, tag, number]

private def fiveWord (a b c d : Fin 4) (r s t u : Bool) : List Junction :=
  .north :: afterRays [(a,r), (b,s), (c,t), (d,u)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem five_rays_classified : ∀ (a b c d : Fin 4) (r s t u : Bool),
    let w := fiveWord a b c d r s t u
    [.east, .west] <+ w → 3 < (w.filter (fun j => !j.switchWalls)).length → ¬ DoubleDescentFourTurns w →
    fiveRayCertified w (fiveRayChoice a b c d r s t u) = true := by
  simp only [DoubleDescentFourTurns]
  decide +kernel

/-- A reduced north-opening word with five rays satisfies completeness
in the remaining four-or-more-turn cases. -/
theorem solveWordCached_complete_of_reduced_five_rays {w : List Junction}
    (count : (w.filter Junction.switchWalls).length = 5) (head : w.head? = some .north)
    (last : w.getLast?.any Junction.switchWalls = true)
    (reduced : TurnContraction.NoEqualTurnPair w) (separated : ¬ [.east, .west] <:+: w)
    (valley : [.east, .west] <+ w) (many : 3 < (w.filter (fun j => !j.switchWalls)).length)
    (other : ¬ DoubleDescentFourTurns w)
    (folded : FlatFoldable (Assignment.fromJunctions false w.get)) : solveWordCached w = true := by
  have nonempty : w ≠ [] := fun eq => by simp [eq] at head
  obtain ⟨j, tail, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  have jNorth : j = .north := by simpa using head
  subst j
  have tailLast (ne : tail ≠ []) : tail.getLast?.any Junction.switchWalls = true := by
    change ([Junction.north] ++ tail).getLast?.any Junction.switchWalls = true at last
    rwa [List.getLast?_append_of_ne_nil _ ne] at last
  obtain ⟨pieces, read, length⟩ := exists_afterRays tail tailLast (fun b part turns =>
    turnBlock_of_factor (part.trans ⟨[.north], [], by simp⟩) turns reduced separated)
  have four : pieces.length = 4 := by
    simp only [List.filter_cons, Junction.switchWalls, ite_true, List.length_cons] at count
    omega
  obtain ⟨a,b,c,d,rfl⟩ : ∃ a b c d, pieces = [a,b,c,d] := by
    rcases pieces with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> simp at four
    obtain rfl := four
    exact ⟨a,b,c,d,rfl⟩
  have classified := five_rays_classified a.1 b.1 c.1 d.1 a.2 b.2 c.2 d.2
  dsimp only at classified
  have same : fiveWord a.1 b.1 c.1 d.1 a.2 b.2 c.2 d.2 = .north :: tail := by
    simpa only [fiveWord, Prod.mk.eta] using congrArg (.north :: ·) read
  rw [same] at classified
  exact complete_of_fiveRayCertified (classified valley many other) folded

/-- The remaining north-opening words have at least six rays and four turns. -/
def RemainingNorthCompletenessAfterFiveRays : Prop :=
  RemainingNorthCompletenessWith (fun w =>
    ¬ (DoubleDescentValleyTail w ∨ DoubleDescentValleyTail (reverseWord w)) →
    ¬ DoubleDescentFourTurns w →
    3 < (w.filter (fun j => !j.switchWalls)).length →
    5 < (w.filter Junction.switchWalls).length →
    FlatFoldable (Assignment.fromJunctions false w.get) → solveWordCached w = true)

theorem solveAssignment_complete_iff_remaining_north_cases_with_six_rays :
    (∀ {n : Nat} (mv : Assignment (n + 1)), FlatFoldable mv → solveAssignment mv = true) ↔
      RemainingNorthCompletenessAfterFiveRays := by
  constructor
  · intro complete w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ head last valley _ _ _ _
    exact (solveAssignment_complete_iff_north_endpoint_with_east_before_west.mp complete) w head last valley
  · intro complete
    apply solveAssignment_complete_iff_remaining_north_cases_after_four_turn_patterns.mpr
    intro w len obs chains turns cont splice alt right nested pairs unarranged rejected count adjusted
      reduced long separated highest smaller head last valley double pattern many rays folded
    by_cases five : (w.filter Junction.switchWalls).length = 5
    · exact solveWordCached_complete_of_reduced_five_rays five head last reduced separated valley many pattern folded
    · exact complete w len obs chains turns cont splice alt right nested pairs unarranged rejected
        count adjusted reduced long separated highest smaller head last valley double pattern many (by omega) folded

/-- The remaining ceiling orders and north-opening cases suffice for
correctness of the assignment solver. -/
theorem solveAssignment_correct_of_remaining_ceiling_and_six_ray_cases
    (orders : ComponentAssembly.RemainingHighestGapOrdersAfterPairedCaps)
    (complete : RemainingNorthCompletenessAfterFiveRays)
    {n : Nat} (mv : Assignment (n + 1)) :
    solveAssignment mv = true ↔ FlatFoldable mv :=
  ⟨ComponentAssembly.solveAssignment_sound_of_compatible_drawing_orders
      (ComponentAssembly.compatibleDrawingOrders_of_remaining_highest_gaps_after_paired_caps orders) mv,
    solveAssignment_complete_iff_remaining_north_cases_with_six_rays.mpr complete mv⟩

private def remainingFourTurns (turns : List Junction) : Prop :=
  turns ∈ [[.east, .east, .east, .west], [.east, .west, .east, .east],
    [.east, .west, .east, .west], [.east, .west, .west, .west],
    [.west, .east, .west, .east], [.west, .west, .east, .west]]

private theorem afterRays_filter_turns (pieces : List (Fin 4 × Bool)) :
    (afterRays pieces).filter (fun j => !j.switchWalls) = (pieces.map Prod.fst).flatMap turnBlock := by
  induction pieces with
  | nil => rfl
  | cons piece tail ih =>
    obtain ⟨kind, label⟩ := piece
    have rayon : (rayLabel label).switchWalls = true := by cases label <;> rfl
    have kept : ∀ k : Fin 4, (turnBlock k).filter (fun j => !j.switchWalls) = turnBlock k := by decide
    simp only [afterRays, List.flatMap_cons, List.filter_append, List.filter_cons, rayon, Bool.not_true,
      Bool.false_eq_true, ite_false, List.filter_nil, List.append_nil, List.map_cons, kept]
    exact congrArg (turnBlock kind ++ ·) ih

private def sixFourTurnWord (shape : Fin 90) (a b c d e : Bool) : List Junction :=
  .north :: afterRays ((sixFourTurnBlocks shape).zip [a, b, c, d, e])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem six_four_turn_blocks_cover : ∀ (a b c d e : Fin 4),
    remainingFourTurns ([a, b, c, d, e].flatMap turnBlock) →
    ∃ shape : Fin 90, sixFourTurnBlocks shape = [a, b, c, d, e] := by
  unfold remainingFourTurns
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem six_four_turn_classified : ∀ (shape : Fin 90) (a b c d e : Bool),
    sixFourTurnCertified (sixFourTurnWord shape a b c d e) (sixFourTurnChoice shape a b c d e) = true := by
  decide +kernel

private theorem doubleDescentValleyTail_of_west_east_east_west {w : List Junction}
    (turns : w.filter (fun j => !j.switchWalls) = [.west, .east, .east, .west]) :
    DoubleDescentValleyTail w := by
  obtain ⟨pre, rest, rfl, rays, _, remaining⟩ := List.filter_eq_cons_iff.mp turns
  have noEast : Junction.east ∉ pre := by
    intro mem
    exact rays _ mem rfl
  exact ⟨pre ++ [.west], rest, by simp, by simp [noEast], remaining⟩

private theorem four_turn_pattern_after_known_cases {w : List Junction}
    (count : (w.filter (fun j => !j.switchWalls)).length = 4)
    (valley : [.east, .west] <+ w)
    (double : ¬ (DoubleDescentValleyTail w ∨ DoubleDescentValleyTail (reverseWord w)))
    (pattern : ¬ DoubleDescentFourTurns w) :
    remainingFourTurns (w.filter (fun j => !j.switchWalls)) := by
  let turns := w.filter (fun j => !j.switchWalls)
  change turns.length = 4 at count
  have four : ∃ a b c d, turns = [a, b, c, d] := by
    rcases turns with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> simp at count
    obtain rfl := count
    exact ⟨a, b, c, d, rfl⟩
  obtain ⟨a, b, c, d, read⟩ := four
  have kind (j : Junction) (mem : j ∈ [a, b, c, d]) : j = .east ∨ j = .west := by
    have someTurn := (List.mem_filter.mp (read.symm ▸ mem : j ∈ turns)).2
    cases j <;> simp_all [Junction.switchWalls]
  have entersValley : [Junction.east, Junction.west] <+ turns := by
    simpa [turns, Junction.switchWalls] using valley.filter (fun j => !j.switchWalls)
  have noWEEW : turns ≠ [.west, .east, .east, .west] :=
    fun eq => double (Or.inl (doubleDescentValleyTail_of_west_east_east_west eq))
  have noEWWE : turns ≠ [.east, .west, .west, .east] := by
    intro eq
    have back : (reverseWord w).filter (fun j => !j.switchWalls) = [.west, .east, .east, .west] := by
      simp only [reverseWord, List.filter_map, Function.comp_def, Junction.switchWalls_reverseTurn, List.filter_reverse]
      change turns.reverse.map Junction.reverseTurn = _
      rw [eq]
      rfl
    exact double (Or.inr (doubleDescentValleyTail_of_west_east_east_west back))
  change remainingFourTurns turns
  rcases kind a (by simp) with rfl | rfl <;> rcases kind b (by simp) with rfl | rfl <;>
    rcases kind c (by simp) with rfl | rfl <;> rcases kind d (by simp) with rfl | rfl <;>
    rw [read] at entersValley ⊢
  all_goals
    first
    | exact (by unfold remainingFourTurns; decide)
    | exact (noWEEW read).elim
    | exact (noEWWE read).elim
    | exact (pattern (Or.inl read)).elim
    | exact (pattern (Or.inr (Or.inl read))).elim
    | exact (pattern (Or.inr (Or.inr read))).elim
    | exact ((by decide : ¬ [Junction.east, Junction.west] <+ _) entersValley).elim

private theorem exists_sixRayBlocks {w : List Junction}
    (count : (w.filter Junction.switchWalls).length = 6) (head : w.head? = some .north)
    (last : w.getLast?.any Junction.switchWalls = true)
    (reduced : TurnContraction.NoEqualTurnPair w) (separated : ¬ [.east, .west] <:+: w) :
    ∃ a b c d e, w = .north :: afterRays [a, b, c, d, e] := by
  have nonempty : w ≠ [] := fun eq => by simp [eq] at head
  obtain ⟨j, tail, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  have jNorth : j = .north := by simpa using head
  subst j
  have tailLast (ne : tail ≠ []) : tail.getLast?.any Junction.switchWalls = true := by
    change ([Junction.north] ++ tail).getLast?.any Junction.switchWalls = true at last
    rwa [List.getLast?_append_of_ne_nil _ ne] at last
  obtain ⟨pieces, read, length⟩ := exists_afterRays tail tailLast (fun b part onlyTurns =>
    turnBlock_of_factor (part.trans ⟨[.north], [], by simp⟩) onlyTurns reduced separated)
  have five : pieces.length = 5 := by
    simp only [List.filter_cons, Junction.switchWalls, ite_true, List.length_cons] at count
    omega
  obtain ⟨a, b, c, d, e, rfl⟩ : ∃ a b c d e, pieces = [a, b, c, d, e] := by
    rcases pieces with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩ <;> simp at five
    obtain rfl := five
    exact ⟨a, b, c, d, e, rfl⟩
  exact ⟨a, b, c, d, e, congrArg (Junction.north :: ·) read.symm⟩

/-- All reduced north-opening, ray-ended words with six rays and four
turns satisfy completeness once the general double-descent families
have been removed. -/
theorem solveWordCached_complete_of_reduced_six_rays_four_turns {w : List Junction}
    (count : (w.filter Junction.switchWalls).length = 6) (head : w.head? = some .north)
    (last : w.getLast?.any Junction.switchWalls = true)
    (reduced : TurnContraction.NoEqualTurnPair w) (separated : ¬ [.east, .west] <:+: w)
    (valley : [.east, .west] <+ w) (turns : (w.filter (fun j => !j.switchWalls)).length = 4)
    (double : ¬ (DoubleDescentValleyTail w ∨ DoubleDescentValleyTail (reverseWord w)))
    (known : ¬ DoubleDescentFourTurns w)
    (folded : FlatFoldable (Assignment.fromJunctions false w.get)) : solveWordCached w = true := by
  have pattern := four_turn_pattern_after_known_cases turns valley double known
  obtain ⟨a, b, c, d, e, read⟩ := exists_sixRayBlocks count head last reduced separated
  have patternOfBlocks : remainingFourTurns ([a.1, b.1, c.1, d.1, e.1].flatMap turnBlock) := by
    rw [read] at pattern
    change remainingFourTurns ((afterRays [a, b, c, d, e]).filter (fun j => !j.switchWalls)) at pattern
    rw [afterRays_filter_turns] at pattern
    exact pattern
  obtain ⟨shape, blocks⟩ := six_four_turn_blocks_cover _ _ _ _ _ patternOfBlocks
  have reads : sixFourTurnWord shape a.2 b.2 c.2 d.2 e.2 = w := by
    rw [sixFourTurnWord, blocks, read]
    cases a
    cases b
    cases c
    cases d
    cases e
    rfl
  have checked := six_four_turn_classified shape a.2 b.2 c.2 d.2 e.2
  rw [reads] at checked
  exact complete_of_sixFourTurnCertified checked folded

private def sixManyTurnCertified (w : List Junction) (choice : Nat) : Bool :=
  let code := choice / 2
  if choice % 2 = 0 then sixFourTurnCertified w code
  else rayWordCertified sixManyTurnDiagram
    (fun i => (sixManyTurnFactor i).map fun c => ⟨c.val, c.property⟩) w code

private theorem complete_of_sixManyTurnCertified {w : List Junction} {choice : Nat}
    (certified : sixManyTurnCertified w choice = true)
    (folded : FlatFoldable (Assignment.fromJunctions false w.get)) : solveWordCached w = true := by
  unfold sixManyTurnCertified at certified
  split at certified
  · exact complete_of_sixFourTurnCertified certified folded
  · exact complete_of_rayWordCertified sixManyTurnDiagram_checked certified folded

private theorem fin_four_cases (a : Fin 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  have cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  exact cases a

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem six_many_turn_classified (a b : Fin 4) :
    ∀ (c d e : Fin 4) (p q r s t : Bool),
      4 < ([a, b, c, d, e].flatMap turnBlock).length →
      [.east, .west] <+ ([a, b, c, d, e].flatMap turnBlock) →
      sixManyTurnCertified (.north :: afterRays [(a, p), (b, q), (c, r), (d, s), (e, t)])
        (sixManyTurnChoice a b c d e p q r s t) = true := by
  rcases fin_four_cases a with rfl | rfl | rfl | rfl <;>
    rcases fin_four_cases b with rfl | rfl | rfl | rfl
  all_goals decide +kernel

/-- Completeness for reduced north-opening, ray-ended words with six rays
and at least five turns. -/
theorem solveWordCached_complete_of_reduced_six_rays_many_turns {w : List Junction}
    (count : (w.filter Junction.switchWalls).length = 6) (head : w.head? = some .north)
    (last : w.getLast?.any Junction.switchWalls = true)
    (reduced : TurnContraction.NoEqualTurnPair w) (separated : ¬ [.east, .west] <:+: w)
    (valley : [.east, .west] <+ w) (turns : 4 < (w.filter (fun j => !j.switchWalls)).length)
    (folded : FlatFoldable (Assignment.fromJunctions false w.get)) : solveWordCached w = true := by
  obtain ⟨⟨a, p⟩, ⟨b, q⟩, ⟨c, r⟩, ⟨d, s⟩, ⟨e, t⟩, rfl⟩ :=
    exists_sixRayBlocks count head last reduced separated
  have turnValley := valley.filter (fun j => !j.switchWalls)
  have skipNorth : (!Junction.north.switchWalls) = false := rfl
  have keepEast : (!Junction.east.switchWalls) = true := rfl
  have keepWest : (!Junction.west.switchWalls) = true := rfl
  simp only [List.filter_cons, skipNorth, keepEast, keepWest, ite_true, Bool.false_eq_true,
    ite_false, List.filter_nil, afterRays_filter_turns, List.map_cons,
    List.map_nil] at turnValley turns
  exact complete_of_sixManyTurnCertified
    (six_many_turn_classified a b c d e p q r s t turns turnValley) folded

open RayDiagram IsolatedRayPair in
/-- A shorter checked drawing can have an unconstrained gap where the
word needs a nonempty balanced block of new rays. -/
def HasBalancedInsertionAtUnconstrainedGap (w : List Junction) : Prop :=
  ∃ (past future : List Run) (r : Run) (pre post : List RayMatching.Mark) (rays : List RayMatching.Ray),
    let left := word (past ++ [{r with marks := []}]) ++ markWord pre
    let right := markWord post ++ nextTurn r future ++ word future
    let gap := r.gapBetweenMarks pre post
    w = left ++ valleyLabels rays ++ right ∧ rays ≠ [] ∧ RayMatching.balance rays = 0 ∧
    check (past ++ r :: future) = true ∧ r.marks = pre ++ post ∧
    constrained (past ++ r :: future) r gap.1 gap.2 = false

theorem HasBalancedInsertionAtUnconstrainedGap.accepted {w : List Junction}
    (shape : HasBalancedInsertionAtUnconstrainedGap w) : solveWordCached w = true := by
  obtain ⟨past, future, r, pre, post, rays, rfl, _, balanced, checked, readMarks, uncovered⟩ := shape
  obtain ⟨runs, valid, read⟩ := (RayDiagram.exists_check_insert_balanced_rays_in_unconstrained_gap
    checked pre post readMarks uncovered rays balanced).2
  exact (AcceptedGap.solveWordCached_iff_diagram _).mpr ⟨runs, read, valid⟩

theorem HasBalancedInsertionAtUnconstrainedGap.accepted_either_direction {w : List Junction}
    (shape : HasBalancedInsertionAtUnconstrainedGap w ∨ HasBalancedInsertionAtUnconstrainedGap (reverseWord w)) :
    solveWordCached w = true := by
  rcases shape with direct | backward
  · exact direct.accepted
  · rw [← solveWordCached_reverseWord w]
    exact backward.accepted

/-- A nonempty balanced suffix can fit inside the final gap of a shorter
checked drawing when no lower run reaches that endpoint. -/
def HasBalancedSuffixAtUncoveredFinish (w : List Junction) : Prop :=
  ∃ (past : List RayDiagram.Run) (last : RayDiagram.Run) (rays : List RayMatching.Ray),
    w = RayDiagram.word (past ++ [last]) ++ valleyLabels rays ∧ rays ≠ [] ∧
    RayMatching.balance rays = 0 ∧ RayDiagram.check (past ++ [last]) = true ∧
    ∀ s ∈ past, s.height < last.height → s.covers last.finish = false

open RayDiagram IsolatedRayPair in
theorem HasBalancedSuffixAtUncoveredFinish.toHasBalancedInsertionAtUnconstrainedGap
    {w : List Junction} (shape : HasBalancedSuffixAtUncoveredFinish w) :
    HasBalancedInsertionAtUnconstrainedGap w := by
  obtain ⟨past, last, rays, rfl, nonempty, balanced, checked, exposed⟩ := shape
  refine ⟨past, [], last, last.marks, [], rays, ?_, nonempty, balanced, checked, by simp,
    final_gap_unconstrained_of_exposed_finish checked exposed⟩
  rw [word_through_run past last []]
  simp [nextTurn, markWord, show word [] = [] from rfl]

theorem HasBalancedSuffixAtUncoveredFinish.accepted {w : List Junction}
    (shape : HasBalancedSuffixAtUncoveredFinish w) : solveWordCached w = true := by
  exact shape.toHasBalancedInsertionAtUnconstrainedGap.accepted

theorem HasBalancedSuffixAtUncoveredFinish.accepted_either_direction {w : List Junction}
    (shape : HasBalancedSuffixAtUncoveredFinish w ∨ HasBalancedSuffixAtUncoveredFinish (reverseWord w)) :
    solveWordCached w = true := by
  rcases shape with direct | backward
  · exact direct.accepted
  · rw [← solveWordCached_reverseWord w]
    exact backward.accepted

open RayDiagram in
/-- An exposed factor can rise to join a west cone. Only the factor read
backwards needs a terminal exposure certificate. -/
theorem HasClearFinishSplice.of_west_cone_and_exposed_factor {leading back : List Junction}
    (noEast : .east ∉ leading) (shape : TerminalExposureTurnPattern back)
    (exposed : ∃ (first : Bool) (layout : TunnelWallOrder first back.get), layout.TerminalPageExposed) :
    HasClearFinishSplice (leading ++ .east :: reverseWord back) := by
  obtain ⟨left, first, readLeft, validLeft, high⟩ := exists_of_no_east_with_highest_finish leading noEast
  obtain ⟨pre, last, valid, read, outside⟩ := shape.extreme_finish exposed
  obtain ⟨right, final, validRight, readRight, extreme⟩ :=
    check_append_no_east_of_extreme_finish valid outside [.west] (by simp)
  refine ⟨leading, back ++ [.west], ?_, ⟨left, first, validLeft, readLeft, .of_highest high⟩,
    ⟨right, final, validRight, readRight.trans (by rw [read]), .of_strict_extreme extreme⟩⟩
  rw [reverseWord_append]
  rfl

/-- A west turn enclosing the factor read backwards supplies the exposure
for the splice with a west cone. -/
theorem HasClearFinishSplice.of_west_cone_and_enclosing_turn {leading back : List Junction}
    (noEast : .east ∉ leading) (shape : TerminalExposureTurnPattern back) {first : Bool}
    (layout : TunnelWallOrder first (back ++ .west :: reverseWord leading).get)
    (encloses : ∀ (q : Fin ((back ++ .west :: reverseWord leading).length + 1)), q.val ≤ back.length →
      InsideTunnel (wallInterval layout.wallRank q)
        (wallInterval layout.wallRank ⟨back.length + 1, by simp⟩)) :
    HasClearFinishSplice (leading ++ .east :: reverseWord back) := by
  obtain ⟨factor, exposed⟩ := layout.exists_prefix_with_terminal_page encloses
  exact HasClearFinishSplice.of_west_cone_and_exposed_factor noEast shape ⟨first, factor, exposed⟩

/-- Four alternating W-E-W-E turns with rays on the outer arms. -/
def WestEastWestEastValley (w : List Junction) : Prop :=
  ∃ left down floor up right : List RayMatching.Ray,
    left ≠ [] ∧ right ≠ [] ∧
    w = valleyLabels left ++ [.west] ++ valleyLabels down ++ [.east] ++ valleyLabels floor ++
      [.west] ++ valleyLabels up ++ [.east] ++ valleyLabels right

/-- The north-opening cases left after the finite certificates, the
alternating valley constructions, and the finish splices. -/
def RemainingNorthCompletenessAfterExposedSplits : Prop :=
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
    ¬ (HasBalancedInsertionAtUnconstrainedGap w ∨ HasBalancedInsertionAtUnconstrainedGap (reverseWord w)) →
    ¬ HasClearFinishSplice w →
    WestLeadingValleyOpeningMatches w →
    WestLeadingValleyOpeningMatches (reverseWord w) →
    FlatFoldable (Assignment.fromJunctions false w.get) → solveWordCached w = true)

theorem solveAssignment_complete_iff_remaining_north_cases_after_exposed_splits :
    (∀ {n : Nat} (mv : Assignment (n + 1)), FlatFoldable mv → solveAssignment mv = true) ↔
      RemainingNorthCompletenessAfterExposedSplits := by
  constructor
  · intro complete w
    repeat intro
    exact (solveAssignment_complete_iff_north_endpoint_with_east_before_west.mp complete) w
      (by assumption) (by assumption) (by assumption) (by assumption)
  · intro complete
    apply solveAssignment_complete_iff_remaining_north_cases_with_six_rays.mpr
    intro w len obs chains turns cont splice alt right nested pairs unarranged rejected count adjusted
      reduced long separated highest smaller head last valley double pattern many rays folded
    by_cases six : (w.filter Junction.switchWalls).length = 6
    · by_cases four : (w.filter (fun j => !j.switchWalls)).length = 4
      · exact solveWordCached_complete_of_reduced_six_rays_four_turns six head last reduced separated
          valley four double pattern folded
      · exact solveWordCached_complete_of_reduced_six_rays_many_turns six head last reduced separated
          valley (by omega) folded
    have larger : 6 < (w.filter Junction.switchWalls).length := by omega
    by_cases leading : DoubleDescentAscentDescent w ∨ DoubleDescentAscentDescent (reverseWord w)
    · exact DoubleDescentAscentDescent.complete_either_direction leading reduced false folded
    by_cases alternating : AlternatingFourTurnValley w
    · exact alternating.complete false folded
    by_cases westEastWestEast : WestEastWestEastValley w
    · obtain ⟨left, down, floor, up, lastArm, leftMarked, rightMarked, rfl⟩ := westEastWestEast
      exact solveWordCached_complete_of_west_east_west_east false left down floor up lastArm
        leftMarked rightMarked folded
    by_cases triple : MatchedTripleDescentValley w ∨ MatchedTripleDescentValley (reverseWord w)
    · exact MatchedTripleDescentValley.complete_either_direction triple false folded
    by_cases combined : CombinedTripleDescentFloor w ∨ CombinedTripleDescentFloor (reverseWord w)
    · exact CombinedTripleDescentFloor.accepted_either_direction combined
    by_cases reflected : ReflectedTurnSuffix w ∨ ReflectedTurnSuffix (reverseWord w)
    · exact ReflectedTurnSuffix.accepted_either_direction_of_smaller reflected smaller folded
    by_cases balancedReflect : BalancedReflectedWestSuffix w ∨ BalancedReflectedWestSuffix (reverseWord w)
    · exact BalancedReflectedWestSuffix.accepted_either_direction balancedReflect
    by_cases nestedFloor : NestedFloorDescent w ∨ NestedFloorDescent (reverseWord w)
    · exact NestedFloorDescent.accepted_either_direction nestedFloor
    by_cases insideFloor : DescentWithinFloorWindow w ∨ DescentWithinFloorWindow (reverseWord w)
    · exact DescentWithinFloorWindow.accepted_either_direction insideFloor
    by_cases terminal : UnmarkedAscentTerminalDescentValley w ∨
        UnmarkedAscentTerminalDescentValley (reverseWord w)
    · exact UnmarkedAscentTerminalDescentValley.complete_either_direction terminal false folded
    by_cases confined : UnmarkedAscentConfinedTerminalDescent w ∨
        UnmarkedAscentConfinedTerminalDescent (reverseWord w)
    · exact UnmarkedAscentConfinedTerminalDescent.accepted_either_direction confined
    by_cases balancedInsertion :
        HasBalancedInsertionAtUnconstrainedGap w ∨ HasBalancedInsertionAtUnconstrainedGap (reverseWord w)
    · exact HasBalancedInsertionAtUnconstrainedGap.accepted_either_direction balancedInsertion
    by_cases split : HasClearFinishSplice w
    · exact split.accepted
    by_contra rejectedWord
    have rejectedBack : solveWordCached (reverseWord w) ≠ true := by
      rw [solveWordCached_reverseWord]
      exact rejectedWord
    have foldedBack := (flatFoldable_iff_reverseWord false w).mp folded
    have opening := WestLeadingValleyOpeningMatches.of_flatFoldable_of_rejected false folded rejectedWord
    have openingBack := WestLeadingValleyOpeningMatches.of_flatFoldable_of_rejected false
      foldedBack rejectedBack
    exact rejectedWord (complete w len obs chains turns cont splice alt right nested pairs unarranged rejected
      count adjusted reduced long separated highest smaller head last valley double pattern many larger leading
      alternating westEastWestEast triple combined reflected balancedReflect nestedFloor insideFloor terminal
      confined balancedInsertion split opening openingBack folded)

/-- Both residual obligations suffice for correctness of the cached solver. -/
theorem solveAssignment_correct_of_remaining_ceiling_and_exposed_split_cases
    (orders : ComponentAssembly.RemainingHighestGapOrdersAfterPairedCaps)
    (complete : RemainingNorthCompletenessAfterExposedSplits)
    {n : Nat} (mv : Assignment (n + 1)) :
    solveAssignment mv = true ↔ FlatFoldable mv :=
  ⟨ComponentAssembly.solveAssignment_sound_of_compatible_drawing_orders
      (ComponentAssembly.compatibleDrawingOrders_of_remaining_highest_gaps_after_paired_caps orders) mv,
    solveAssignment_complete_iff_remaining_north_cases_after_exposed_splits.mpr complete mv⟩

end MapFolding.GluingCandidate
