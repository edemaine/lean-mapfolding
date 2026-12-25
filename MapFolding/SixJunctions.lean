import MapFolding.FiveJunctions
import MapFolding.PeakStack
import MapFolding.RayReflection
import MapFolding.ValleyObstructions
import MapFolding.SixJunctionsWitnesses

/-! Finite certificates for six-junction valley cores. A positive
certificate carries a checked stack and ray diagram. A negative
certificate cites an obstruction that persists in any context. -/

namespace MapFolding.GluingCandidate

open List SixJunctionsInternal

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

private theorem alternatingValleyWord_1_ft (l r : Junction) :
    alternatingValleyWord l r 1 false true = [l, .east, .west, .east, r] := by
  simp only [alternatingValleyWord, Bool.false_eq_true, ↓reduceIte,
    show 2 * 1 = 2 from rfl, List.ofFn_succ, List.ofFn_zero,
    List.cons_append, List.nil_append]
  rfl

private theorem alternatingValleyWord_2_ff (l r : Junction) :
    alternatingValleyWord l r 2 false false = [l, .east, .west, .east, .west, r] := by
  simp only [alternatingValleyWord, Bool.false_eq_true, ↓reduceIte,
    show 2 * 2 = 4 from rfl, List.ofFn_succ, List.ofFn_zero,
    List.cons_append, List.nil_append]
  rfl

private theorem alternatingValleyWord_1_tt (l r : Junction) :
    alternatingValleyWord l r 1 true true = [l, .west, .east, .west, .east, r] := by
  simp only [alternatingValleyWord, ↓reduceIte,
    show 2 * 1 = 2 from rfl, List.ofFn_succ, List.ofFn_zero,
    List.cons_append, List.nil_append]
  rfl

private theorem alternatingValleyWord_1_tf (l r : Junction) :
    alternatingValleyWord l r 1 true false = [l, .west, .east, .west, r] := by
  simp only [alternatingValleyWord, Bool.false_eq_true, ↓reduceIte,
    show 2 * 1 = 2 from rfl, List.ofFn_succ, List.ofFn_zero,
    List.cons_append, List.nil_append]
  rfl

private theorem negativeWords_obstruct {p w : List Junction}
    (mem : p ∈ negativeWords) (factor : p <:+: w) : KnownValleyObstruction w := by
  simp only [negativeWords, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact (odd .north .north 3 rfl rfl (by decide)).obstructs factor
  · exact (odd .north .south 3 rfl rfl (by decide)).obstructs factor
  · exact (unaligned .north .south [.south, .north] rfl rfl (by decide) (by decide) (by decide)).obstructs factor
  · exact (unaligned .north .north [.south, .south] rfl rfl (by decide) (by decide) (by decide)).obstructs factor
  · exact (mismatched .north .south .east .north rfl rfl (by decide) (by decide) rfl).obstructs factor
  · exact (mismatched .north .south .east .south rfl rfl (by decide) (by decide) rfl).obstructs factor
  · exact (unaligned .north .north [.south] rfl rfl (by decide) (by decide) (by decide)).obstructs factor
  · exact (mismatched .north .south .south .north rfl rfl (by decide) (by decide) rfl).obstructs factor
  · exact (mismatched .north .south .south .south rfl rfl (by decide) (by decide) rfl).obstructs factor
  · exact (descents .north .north 2 (by decide) rfl rfl).obstructs factor
  · exact (descents .north .south 2 (by decide) rfl rfl).obstructs factor
  · exact (alternating .north .north 1 false true (by decide) rfl rfl).obstructs
      (by simpa only [alternating, alternatingValleyWord_1_ft] using factor)
  · exact (alternating .north .south 1 false true (by decide) rfl rfl).obstructs
      (by simpa only [alternating, alternatingValleyWord_1_ft] using factor)
  · exact (alternating .north .north 2 false false (by decide) rfl rfl).obstructs
      (by simpa only [alternating, alternatingValleyWord_2_ff] using factor)
  · exact (alternating .north .south 2 false false (by decide) rfl rfl).obstructs
      (by simpa only [alternating, alternatingValleyWord_2_ff] using factor)
  · exact (odd .north .north 1 rfl rfl (by decide)).obstructs factor
  · exact (odd .north .south 1 rfl rfl (by decide)).obstructs factor
  · exact (alternating .north .north 1 true true (by decide) rfl rfl).obstructs
      (by simpa only [alternating, alternatingValleyWord_1_tt] using factor)
  · exact (alternating .north .south 1 true true (by decide) rfl rfl).obstructs
      (by simpa only [alternating, alternatingValleyWord_1_tt] using factor)
  · exact (alternating .north .south 1 true false (by decide) rfl rfl).obstructs
      (by simpa only [alternating, alternatingValleyWord_1_tf] using factor)
  · exact (odd .south .north 3 rfl rfl (by decide)).obstructs factor
  · exact (odd .south .south 3 rfl rfl (by decide)).obstructs factor
  · exact (unaligned .south .south [.north, .north] rfl rfl (by decide) (by decide) (by decide)).obstructs factor
  · exact (mismatched .south .north .east .north rfl rfl (by decide) (by decide) rfl).obstructs factor
  · exact (mismatched .south .north .east .south rfl rfl (by decide) (by decide) rfl).obstructs factor
  · exact (mismatched .south .north .north .north rfl rfl (by decide) (by decide) rfl).obstructs factor
  · exact (mismatched .south .north .north .south rfl rfl (by decide) (by decide) rfl).obstructs factor
  · exact (unaligned .south .south [.north] rfl rfl (by decide) (by decide) (by decide)).obstructs factor
  · exact (descents .south .north 2 (by decide) rfl rfl).obstructs factor
  · exact (descents .south .south 2 (by decide) rfl rfl).obstructs factor
  · exact (alternating .south .south 1 false true (by decide) rfl rfl).obstructs
      (by simpa only [alternating, alternatingValleyWord_1_ft] using factor)
  · exact (alternating .south .south 2 false false (by decide) rfl rfl).obstructs
      (by simpa only [alternating, alternatingValleyWord_2_ff] using factor)
  · exact (odd .south .south 1 rfl rfl (by decide)).obstructs factor
  · exact (alternating .south .south 1 true true (by decide) rfl rfl).obstructs
      (by simpa only [alternating, alternatingValleyWord_1_tt] using factor)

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
  · obtain ⟨p, hp, read⟩ := List.any_eq_true.mp neg
    have rejected : KnownValleyObstruction (leading ++ (w ++ trailing)) :=
      negativeWords_obstruct hp ((isInfix_of_isInfixBool read).trans (List.infix_append' leading w trailing))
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
