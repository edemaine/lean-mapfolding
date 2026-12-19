import MapFolding.FiveJunctions
import MapFolding.PeakStack
import MapFolding.RayReflection
import MapFolding.ValleyObstructions

/-! Finite certificates for six-junction valley cores. A positive
certificate carries a checked stack and ray diagram. A negative
certificate cites an obstruction that persists in any context. -/

namespace MapFolding.GluingCandidate

open List

private structure FoldingWitness where
  walls : Array (Nat × Nat)
  runs : List RayDiagram.Run

private def FoldingWitness.word (w : FoldingWitness) : List Junction :=
  RayDiagram.word w.runs

private def FoldingWitness.stack (w : FoldingWitness) : Ranking (w.word.length + 1) :=
  rankingOfWallPairs w.word.get (fun i => w.walls[i.val]?.getD (0, 0))

private def FoldingWitness.checked (w : FoldingWitness) : Bool :=
  RayDiagram.check w.runs && checkStack (Assignment.fromJunctions false w.word.get) w.stack

-- One representative under traversal reversal and exchanging north and south.
private def witnesses : List FoldingWitness := [
  -- NEENWN
  ⟨#[(5, 6), (7, 12), (8, 11), (9, 10), (1, 2), (0, 3), (4, 13)],
    [⟨2, 5, 2, [(3, .north)]⟩, ⟨5, 4, 1, []⟩, ⟨4, 7, 0, [(6, .north)]⟩, ⟨7, 0, 3, [(1, .north)]⟩]⟩,
  -- NEENWS
  ⟨#[(5, 6), (7, 12), (8, 11), (9, 10), (3, 4), (2, 13), (0, 1)],
    [⟨2, 5, 2, [(3, .north)]⟩, ⟨5, 4, 1, []⟩, ⟨4, 7, 0, [(6, .north)]⟩, ⟨7, 0, 3, [(1, .south)]⟩]⟩,
  -- NEESWN
  ⟨#[(1, 2), (3, 8), (4, 7), (5, 6), (9, 10), (0, 11), (12, 13)],
    [⟨2, 5, 2, [(3, .north)]⟩, ⟨5, 4, 1, []⟩, ⟨4, 7, 0, [(6, .south)]⟩, ⟨7, 0, 3, [(1, .north)]⟩]⟩,
  -- NEESWS
  ⟨#[(0, 1), (2, 13), (3, 12), (5, 6), (9, 10), (8, 11), (4, 7)],
    [⟨2, 5, 2, [(3, .north)]⟩, ⟨5, 4, 1, []⟩, ⟨4, 7, 0, [(6, .south)]⟩, ⟨7, 0, 3, [(1, .south)]⟩]⟩,
  -- NEEWEN
  ⟨#[(5, 6), (7, 12), (8, 11), (9, 10), (0, 13), (3, 4), (1, 2)],
    [⟨3, 6, 2, [(4, .north)]⟩, ⟨6, 5, 1, []⟩, ⟨5, 7, 0, []⟩, ⟨7, 0, 4, []⟩, ⟨0, 2, 3, [(1, .north)]⟩]⟩,
  -- NEEWES
  ⟨#[(4, 5), (7, 12), (8, 11), (9, 10), (0, 13), (1, 2), (3, 6)],
    [⟨2, 6, 2, [(4, .north)]⟩, ⟨6, 5, 1, []⟩, ⟨5, 7, 0, []⟩, ⟨7, 0, 4, []⟩, ⟨0, 3, 3, [(1, .south)]⟩]⟩,
  -- NEEWNN
  ⟨#[(4, 5), (6, 11), (7, 10), (8, 9), (3, 12), (0, 1), (2, 13)],
    [⟨3, 6, 2, [(4, .north)]⟩, ⟨6, 5, 1, []⟩, ⟨5, 7, 0, []⟩, ⟨7, 0, 3, [(2, .north), (1, .north)]⟩]⟩,
  -- NEEWNS
  ⟨#[(5, 6), (7, 12), (8, 11), (9, 10), (4, 13), (2, 3), (0, 1)],
    [⟨3, 6, 2, [(4, .north)]⟩, ⟨6, 5, 1, []⟩, ⟨5, 7, 0, []⟩, ⟨7, 0, 3, [(2, .north), (1, .south)]⟩]⟩,
  -- NEEWSN
  ⟨#[(1, 2), (3, 8), (4, 7), (5, 6), (0, 9), (10, 11), (12, 13)],
    [⟨3, 6, 2, [(4, .north)]⟩, ⟨6, 5, 1, []⟩, ⟨5, 7, 0, []⟩, ⟨7, 0, 3, [(2, .south), (1, .north)]⟩]⟩,
  -- NEEWSS
  ⟨#[(2, 3), (4, 9), (5, 8), (6, 7), (1, 10), (12, 13), (0, 11)],
    [⟨3, 6, 2, [(4, .north)]⟩, ⟨6, 5, 1, []⟩, ⟨5, 7, 0, []⟩, ⟨7, 0, 3, [(2, .south), (1, .south)]⟩]⟩,
  -- NEEWWN
  ⟨#[(4, 5), (6, 11), (7, 10), (8, 9), (3, 12), (2, 13), (0, 1)],
    [⟨0, 3, 2, [(1, .north)]⟩, ⟨3, 2, 1, []⟩, ⟨2, 5, 0, []⟩, ⟨5, 4, 3, []⟩, ⟨4, 7, 4, [(6, .north)]⟩]⟩,
  -- NEEWWS
  ⟨#[(0, 1), (2, 13), (3, 12), (6, 7), (5, 8), (4, 9), (10, 11)],
    [⟨0, 3, 2, [(1, .north)]⟩, ⟨3, 2, 1, []⟩, ⟨2, 5, 0, []⟩, ⟨5, 4, 3, []⟩, ⟨4, 7, 4, [(6, .south)]⟩]⟩,
  -- NENNWN
  ⟨#[(3, 6), (7, 10), (8, 9), (4, 5), (11, 12), (2, 13), (0, 1)],
    [⟨2, 4, 1, [(3, .north)]⟩, ⟨4, 0, 0, [(3, .north), (1, .north)]⟩, ⟨0, 6, 2, [(5, .north)]⟩]⟩,
  -- NENNWS
  ⟨#[(1, 4), (5, 8), (6, 7), (2, 3), (9, 10), (0, 11), (12, 13)],
    [⟨2, 4, 1, [(3, .north)]⟩, ⟨4, 0, 0, [(3, .north), (1, .north)]⟩, ⟨0, 6, 2, [(5, .south)]⟩]⟩,
  -- NENSWN
  ⟨#[(5, 8), (9, 12), (10, 11), (6, 7), (3, 4), (2, 13), (0, 1)],
    [⟨2, 4, 1, [(3, .north)]⟩, ⟨4, 0, 0, [(3, .north), (1, .south)]⟩, ⟨0, 6, 2, [(5, .north)]⟩]⟩,
  -- NENSWS
  ⟨#[(5, 8), (9, 12), (10, 11), (6, 7), (1, 2), (0, 3), (4, 13)],
    [⟨2, 4, 1, [(3, .north)]⟩, ⟨4, 0, 0, [(3, .north), (1, .south)]⟩, ⟨0, 6, 2, [(5, .south)]⟩]⟩,
  -- NENWEN
  ⟨#[(3, 8), (9, 12), (10, 11), (6, 7), (0, 13), (1, 2), (4, 5)],
    [⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 6, 3, []⟩, ⟨6, 4, 2, [(5, .north)]⟩]⟩,
  -- NENWES
  ⟨#[(5, 8), (9, 12), (10, 11), (6, 7), (0, 13), (3, 4), (1, 2)],
    [⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 6, 3, []⟩, ⟨6, 4, 2, [(5, .south)]⟩]⟩,
  -- NENWNN
  ⟨#[(1, 6), (9, 12), (10, 11), (2, 5), (0, 7), (8, 13), (3, 4)],
    [⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 6, 2, [(4, .north), (5, .north)]⟩]⟩,
  -- NENWNS
  ⟨#[(1, 4), (5, 8), (6, 7), (2, 3), (0, 9), (10, 11), (12, 13)],
    [⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 6, 2, [(4, .north), (5, .south)]⟩]⟩,
  -- NENWSN
  ⟨#[(5, 8), (9, 12), (10, 11), (6, 7), (4, 13), (2, 3), (0, 1)],
    [⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 6, 2, [(4, .south), (5, .north)]⟩]⟩,
  -- NENWSS
  ⟨#[(4, 7), (8, 11), (9, 10), (5, 6), (3, 12), (0, 1), (2, 13)],
    [⟨1, 3, 1, [(2, .north)]⟩, ⟨3, 0, 0, [(2, .north)]⟩, ⟨0, 6, 2, [(4, .south), (5, .south)]⟩]⟩,
  -- NEWWEN
  ⟨#[(1, 2), (4, 13), (7, 10), (6, 11), (5, 12), (8, 9), (0, 3)],
    [⟨0, 5, 4, [(1, .north)]⟩, ⟨5, 3, 1, []⟩, ⟨3, 4, 2, []⟩, ⟨4, 2, 3, []⟩, ⟨2, 7, 0, [(6, .north)]⟩]⟩,
  -- NEWWES
  ⟨#[(0, 1), (2, 13), (9, 10), (8, 11), (3, 12), (4, 5), (6, 7)],
    [⟨0, 5, 4, [(1, .north)]⟩, ⟨5, 3, 1, []⟩, ⟨3, 4, 2, []⟩, ⟨4, 2, 3, []⟩, ⟨2, 7, 0, [(6, .south)]⟩]⟩,
  -- NEWWNN
  ⟨#[(0, 5), (6, 13), (9, 10), (8, 11), (7, 12), (1, 2), (3, 4)],
    [⟨0, 7, 3, [(1, .north)]⟩, ⟨7, 5, 0, []⟩, ⟨5, 6, 1, []⟩, ⟨6, 2, 2, [(4, .north), (3, .north)]⟩]⟩,
  -- NEWWNS
  ⟨#[(0, 5), (6, 13), (9, 10), (8, 11), (7, 12), (3, 4), (1, 2)],
    [⟨0, 7, 3, [(1, .north)]⟩, ⟨7, 5, 0, []⟩, ⟨5, 6, 1, []⟩, ⟨6, 2, 2, [(4, .north), (3, .south)]⟩]⟩,
  -- NEWWSN
  ⟨#[(0, 1), (2, 13), (5, 6), (4, 7), (3, 8), (9, 10), (11, 12)],
    [⟨0, 7, 3, [(1, .north)]⟩, ⟨7, 5, 0, []⟩, ⟨5, 6, 1, []⟩, ⟨6, 2, 2, [(4, .south), (3, .north)]⟩]⟩,
  -- NEWWSS
  ⟨#[(0, 1), (2, 13), (5, 6), (4, 9), (3, 10), (11, 12), (7, 8)],
    [⟨0, 7, 3, [(1, .north)]⟩, ⟨7, 5, 0, []⟩, ⟨5, 6, 1, []⟩, ⟨6, 2, 2, [(4, .south), (3, .south)]⟩]⟩]

private def positives : List (List Junction) :=
  witnesses.map FoldingWitness.word ++ witnesses.map (reflectWord ∘ FoldingWitness.word)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem witnesses_checked : witnesses.all FoldingWitness.checked = true := by decide +kernel

private theorem base_witness_correct {c : FoldingWitness} (mem : c ∈ witnesses) :
    solveWordCached c.word = true ∧ FlatFoldable (Assignment.fromJunctions false c.word.get) := by
  obtain ⟨diagram, stack⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp witnesses_checked c mem)
  exact ⟨(AcceptedGap.solveWordCached_iff_diagram _).mpr ⟨c.runs, rfl, diagram⟩,
    ⟨c.stack, (checkStack_iff _ _).mp stack⟩⟩

private theorem witness_correct {w : List Junction} (mem : w ∈ positives) :
    solveWordCached w = true ∧ FlatFoldable (Assignment.fromJunctions false w.get) := by
  rcases List.mem_append.mp mem with direct | reflected
  · obtain ⟨c, inTable, rfl⟩ := List.mem_map.mp direct
    exact base_witness_correct inTable
  · obtain ⟨c, inTable, rfl⟩ := List.mem_map.mp reflected
    obtain ⟨accepted, folded⟩ := base_witness_correct inTable
    exact ⟨(solveWordCached_reflectWord c.word).trans accepted,
      (flatFoldable_iff_reflectWord false c.word).mp folded⟩

private structure RejectionWitness where
  word : List Junction
  obstructs : ∀ {w : List Junction}, word <:+: w → KnownValleyObstruction w

private def odd (left right : Junction) (count : Nat) (rayL : left.switchWalls = true)
    (rayR : right.switchWalls = true) (parity : count % 2 = 1) : RejectionWitness :=
  ⟨left :: (replicate count .east ++ [.west, right]),
    fun factor => Or.inl (Or.inl ⟨left, right, count, rayL, rayR, parity, factor⟩)⟩

private def alternating (left right : Junction) (count : Nat) (extraWest extraEast : Bool)
    (positive : 0 < count) (rayL : left.switchWalls = true) (rayR : right.switchWalls = true) :
    RejectionWitness :=
  ⟨alternatingValleyWord left right count extraWest extraEast, fun factor =>
    Or.inr (Or.inl (RayBoundedAlternatingValleys.of_factor positive rayL rayR factor))⟩

private def unaligned (left right : Junction) (middle : List Junction)
    (rayL : left.switchWalls = true) (rayR : right.switchWalls = true)
    (middleRays : ∀ j : Fin middle.length, (middle.get j).switchWalls = true)
    (noLeft : ∀ j : Fin middle.length, j.val % 2 = 0 → middle.get j ≠ left)
    (noRight : ∀ j : Fin middle.length, j.val % 2 = (middle.length + 3) % 2 → middle.get j ≠ right) :
    RejectionWitness :=
  ⟨left :: .east :: (middle ++ [.west, right]), fun factor =>
    Or.inr (Or.inr (Or.inl (ValleyWithoutAlignedRays.of_factor rayL rayR middleRays noLeft noRight factor)))⟩

private def mismatched (left middle next right : Junction)
    (leftRay : left.switchWalls = true) (middleRay : middle.switchWalls = true)
    (mismatch : middle ≠ left) (nextKind : next.switchWalls = true ∨ next = .east)
    (rightRay : right.switchWalls = true) : RejectionWitness :=
  ⟨[left, .east, middle, .west, next, right], fun factor =>
    Or.inr (Or.inr (Or.inr (Or.inl
      (ExtendedMismatchedValley.of_factor leftRay middleRay mismatch nextKind rightRay factor))))⟩

private def descents (left right : Junction) (count : Nat) (positive : 0 < count)
    (rayL : left.switchWalls = true) (rayR : right.switchWalls = true) : RejectionWitness :=
  ⟨left :: .east :: .west :: (replicate count .east ++ [right]), fun factor =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (DescentsAfterValley.of_factor positive rayL rayR factor)))))⟩

private def negatives : List RejectionWitness := [
  odd .north .north 3 rfl rfl (by decide),
  odd .north .south 3 rfl rfl (by decide),
  unaligned .north .south [.south, .north] rfl rfl (by decide) (by decide) (by decide),
  unaligned .north .north [.south, .south] rfl rfl (by decide) (by decide) (by decide),
  mismatched .north .south .east .north rfl rfl (by decide) (by decide) rfl,
  mismatched .north .south .east .south rfl rfl (by decide) (by decide) rfl,
  unaligned .north .north [.south] rfl rfl (by decide) (by decide) (by decide),
  mismatched .north .south .south .north rfl rfl (by decide) (by decide) rfl,
  mismatched .north .south .south .south rfl rfl (by decide) (by decide) rfl,
  descents .north .north 2 (by decide) rfl rfl,
  descents .north .south 2 (by decide) rfl rfl,
  alternating .north .north 1 false true (by decide) rfl rfl,
  alternating .north .south 1 false true (by decide) rfl rfl,
  alternating .north .north 2 false false (by decide) rfl rfl,
  alternating .north .south 2 false false (by decide) rfl rfl,
  odd .north .north 1 rfl rfl (by decide),
  odd .north .south 1 rfl rfl (by decide),
  alternating .north .north 1 true true (by decide) rfl rfl,
  alternating .north .south 1 true true (by decide) rfl rfl,
  alternating .north .south 1 true false (by decide) rfl rfl,
  odd .south .north 3 rfl rfl (by decide),
  odd .south .south 3 rfl rfl (by decide),
  unaligned .south .south [.north, .north] rfl rfl (by decide) (by decide) (by decide),
  mismatched .south .north .east .north rfl rfl (by decide) (by decide) rfl,
  mismatched .south .north .east .south rfl rfl (by decide) (by decide) rfl,
  mismatched .south .north .north .north rfl rfl (by decide) (by decide) rfl,
  mismatched .south .north .north .south rfl rfl (by decide) (by decide) rfl,
  unaligned .south .south [.north] rfl rfl (by decide) (by decide) (by decide),
  descents .south .north 2 (by decide) rfl rfl,
  descents .south .south 2 (by decide) rfl rfl,
  alternating .south .south 1 false true (by decide) rfl rfl,
  alternating .south .south 2 false false (by decide) rfl rfl,
  odd .south .south 1 rfl rfl (by decide),
  alternating .south .south 1 true true (by decide) rfl rfl]
private def classified (w : List Junction) : Bool :=
  positives.any (fun c => c == w) || negatives.any (fun c => decide (c.word <:+: w))

private def letter (i : Fin 4) : Junction := ![.north, .south, .east, .west] i

private def ray (north : Bool) : Junction := if north then .north else .south

private def sixWord (a : Bool) (b c d e : Fin 4) (f : Bool) : List Junction :=
  [ray a, letter b, letter c, letter d, letter e, ray f]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem all_six_classified : ∀ (a : Bool) (b c d e : Fin 4) (f : Bool),
    let word := sixWord a b c d e f
    [.east, .west] <+ word → classified word = true ∨ classified (reverseWord word) = true := by
  decide

private theorem letter_surjective : Function.Surjective letter := by
  intro j
  cases j
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

private theorem exists_ray {j : Junction} (isRay : j.switchWalls = true) : ∃ b, ray b = j := by
  cases j
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩
  · contradiction
  · contradiction

private abbrev Turns (w : List Junction) : Prop := ∀ j ∈ w, j = .east ∨ j = .west

private theorem contextual_correct_of_classified (leading w trailing : List Junction)
    (leftTurns : Turns leading) (rightTurns : Turns trailing)
    (known : classified w = true) :
    solveWordCached (leading ++ (w ++ trailing)) = true ↔
      FlatFoldable (Assignment.fromJunctions false (leading ++ (w ++ trailing)).get) := by
  rcases Bool.or_eq_true_iff.mp known with pos | neg
  · obtain ⟨c, mem, read⟩ := List.any_eq_true.mp pos
    have eq : c = w := beq_iff_eq.mp read
    obtain ⟨accepted, folded⟩ := witness_correct mem
    rw [eq] at accepted folded
    rw [flatFoldable_iff_prepend_terminal_turns false leading (w ++ trailing) leftTurns,
      flatFoldable_iff_append_terminal_turns false w trailing rightTurns]
    exact ⟨fun _ => folded, fun _ =>
      solveWordCached_prepend_turns (solveWordCached_append_turns accepted rightTurns) leftTurns⟩
  · obtain ⟨c, _, read⟩ := List.any_eq_true.mp neg
    have rejected : KnownValleyObstruction (leading ++ (w ++ trailing)) :=
      c.obstructs ((of_decide_eq_true read).trans (List.infix_append' leading w trailing))
    exact iff_of_false (by rw [rejected.solveWordCached_eq_false]; decide) (rejected.not_flatFoldable false)

private theorem reverse_turns {w : List Junction} (hw : Turns w) : Turns (reverseWord w) := by
  intro j mem
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mem
  rcases hw k (List.mem_reverse.mp hk) with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem contextual_correct_of_six_ray_endpoints (leading w trailing : List Junction)
    (leftTurns : Turns leading) (rightTurns : Turns trailing) (length : w.length = 6)
    (firstRay : w.head?.any Junction.switchWalls = true)
    (lastRay : w.getLast?.any Junction.switchWalls = true) :
    solveWordCached (leading ++ (w ++ trailing)) = true ↔
      FlatFoldable (Assignment.fromJunctions false (leading ++ (w ++ trailing)).get) := by
  by_cases valley : [.east, .west] <+ w
  · have classification : classified w = true ∨ classified (reverseWord w) = true := by
      rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, rest⟩⟩⟩⟩⟩⟩ <;> simp at length
      subst rest
      obtain ⟨a, rfl⟩ := exists_ray firstRay
      obtain ⟨f, rfl⟩ := exists_ray lastRay
      obtain ⟨b, rfl⟩ := letter_surjective b
      obtain ⟨c, rfl⟩ := letter_surjective c
      obtain ⟨d, rfl⟩ := letter_surjective d
      obtain ⟨e, rfl⟩ := letter_surjective e
      exact all_six_classified a b c d e f valley
    rcases classification with direct | reversed
    · exact contextual_correct_of_classified leading w trailing leftTurns rightTurns direct
    · rw [← solveWordCached_reverseWord (leading ++ (w ++ trailing)),
        flatFoldable_iff_reverseWord false (leading ++ (w ++ trailing)),
        reverseWord_append, reverseWord_append, List.append_assoc]
      exact contextual_correct_of_classified (reverseWord trailing) (reverseWord w) (reverseWord leading)
        (reverse_turns rightTurns) (reverse_turns leftTurns) reversed
  · exact solveWordCached_iff_flatFoldable_of_peak_core false leading w trailing leftTurns rightTurns valley


private theorem turns_append {u v : List Junction} (hu : Turns u) (hv : Turns v) : Turns (u ++ v) :=
  fun j mem => (List.mem_append.mp mem).elim (hu j) (hv j)

private theorem turn_singleton {j : Junction} (notRay : j.switchWalls ≠ true) : Turns [j] := by
  intro k mem
  obtain rfl := List.mem_singleton.mp mem
  cases k <;> simp_all [Junction.switchWalls]

/-- The solver agrees with static flat foldability when the core has at
most six junctions and the exterior letters are turns. -/
theorem solveWordCached_iff_flatFoldable_of_core_length_le_six (leading w trailing : List Junction)
    (length : w.length ≤ 6)
    (leftTurns : ∀ j ∈ leading, j = .east ∨ j = .west)
    (rightTurns : ∀ j ∈ trailing, j = .east ∨ j = .west) :
    solveWordCached (leading ++ (w ++ trailing)) = true ↔
      FlatFoldable (Assignment.fromJunctions false (leading ++ (w ++ trailing)).get) := by
  by_cases short : w.length ≤ 5
  · exact solveWordCached_iff_flatFoldable_of_core_length_le_five leading w trailing short leftTurns rightTurns
  have six : w.length = 6 := by omega
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, rest⟩⟩⟩⟩⟩⟩ <;> simp at six
  subst rest
  by_cases leftRay : a.switchWalls = true
  · by_cases rightRay : f.switchWalls = true
    · exact contextual_correct_of_six_ray_endpoints leading [a, b, c, d, e, f] trailing
        leftTurns rightTurns rfl leftRay rightRay
    · exact solveWordCached_iff_flatFoldable_of_core_length_le_five leading [a, b, c, d, e]
        ([f] ++ trailing) (by simp) leftTurns (turns_append (turn_singleton rightRay) rightTurns)
  · let correct (v : List Junction) :=
      solveWordCached v = true ↔ FlatFoldable (Assignment.fromJunctions false v.get)
    have result : correct ((leading ++ [a]) ++ ([b, c, d, e, f] ++ trailing)) :=
      solveWordCached_iff_flatFoldable_of_core_length_le_five (leading ++ [a]) [b, c, d, e, f] trailing
        (by simp) (turns_append leftTurns (turn_singleton leftRay)) rightTurns
    rw [List.append_assoc] at result
    exact result

/-- The cached solver is correct for every word of length at most six. -/
theorem solveWordCached_iff_flatFoldable_of_length_le_six (w : List Junction) (length : w.length ≤ 6) :
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions false w.get) := by
  let correct (v : List Junction) :=
    solveWordCached v = true ↔ FlatFoldable (Assignment.fromJunctions false v.get)
  have result : correct ([] ++ (w ++ [])) :=
    solveWordCached_iff_flatFoldable_of_core_length_le_six [] w [] length (by simp) (by simp)
  rw [List.nil_append, List.append_nil] at result
  exact result

end MapFolding.GluingCandidate
