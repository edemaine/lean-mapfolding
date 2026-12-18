import MapFolding.EvenDescentValleyDiagram
import MapFolding.EvenTurnChainsStack
import MapFolding.OddValley

/-! The parity characterization of a ray-bounded descent and ascent. -/

namespace MapFolding

/-- Specialize the even-chain stack to one ascent. -/
theorem flatFoldable_of_even_descent_valley (first : Bool) (k : Nat) {left right : Junction}
    (rayL : left.switchWalls = true) (rayR : right.switchWalls = true) (even : k % 2 = 0) :
    FlatFoldable (Assignment.fromJunctions first (left :: (List.replicate k .east ++ [.west, right])).get) :=
  flatFoldable_of_even_turn_chains first k 1 rayL rayR (by decide) even

end MapFolding

namespace MapFolding.GluingCandidate

/-- A ray-bounded chain of descents followed by a single ascent, in
either traversal direction. -/
def RayBoundedDescentValley (w : List Junction) : Prop :=
  ∃ (left right : Junction) (count : Nat), left.switchWalls = true ∧ right.switchWalls = true ∧
    (w = left :: (List.replicate count .east ++ [.west, right]) ∨
      reverseWord w = left :: (List.replicate count .east ++ [.west, right]))

private theorem descent_valley_parity (first : Bool) (k : Nat) {left right : Junction}
    (rayL : left.switchWalls = true) (rayR : right.switchWalls = true) :
    let w := left :: (List.replicate k .east ++ [.west, right])
    (solveWordCached w = true ↔ k % 2 = 0) ∧
      (FlatFoldable (Assignment.fromJunctions first w.get) ↔ k % 2 = 0) := by
  intro w
  by_cases even : k % 2 = 0
  · have accepted := (AcceptedGap.solveWordCached_iff_diagram w).mpr
      (RayDiagram.exists_check_even_descent_valley k rayL rayR even)
    exact ⟨⟨fun _ => even, fun _ => accepted⟩,
      ⟨fun _ => even, fun _ => flatFoldable_of_even_descent_valley first k rayL rayR even⟩⟩
  · have odd : k % 2 = 1 := by omega
    have blocked : OddTurnValley w := Or.inl ⟨left, right, k, rayL, rayR, odd, List.infix_refl _⟩
    exact ⟨iff_of_false (by rw [blocked.solveWordCached_eq_false]; decide) even,
      iff_of_false (blocked.not_flatFoldable first) even⟩

/-- Both the solver and the static stack model accept a ray-bounded
descent valley exactly when its descent chain has even length. -/
theorem solveWordCached_eq_true_iff_even_descent_valley (k : Nat) {left right : Junction}
    (rayL : left.switchWalls = true) (rayR : right.switchWalls = true) :
    solveWordCached (left :: (List.replicate k .east ++ [.west, right])) = true ↔ k % 2 = 0 :=
  (descent_valley_parity false k rayL rayR).1

theorem flatFoldable_iff_even_descent_valley (first : Bool) (k : Nat) {left right : Junction}
    (rayL : left.switchWalls = true) (rayR : right.switchWalls = true) :
    FlatFoldable (Assignment.fromJunctions first (left :: (List.replicate k .east ++ [.west, right])).get) ↔
      k % 2 = 0 :=
  (descent_valley_parity first k rayL rayR).2

private theorem descent_context_correct (first : Bool) (leading trailing : List Junction) (k : Nat)
    {left right : Junction} (rayL : left.switchWalls = true) (rayR : right.switchWalls = true)
    (leftTurns : ∀ j ∈ leading, j = .east ∨ j = .west)
    (rightTurns : ∀ j ∈ trailing, j = .east ∨ j = .west) :
    let w := left :: (List.replicate k .east ++ [.west, right])
    solveWordCached (leading ++ (w ++ trailing)) = true ↔
      FlatFoldable (Assignment.fromJunctions first (leading ++ (w ++ trailing)).get) := by
  intro w
  by_cases even : k % 2 = 0
  · have accepted := (solveWordCached_eq_true_iff_even_descent_valley k rayL rayR).mpr even
    rw [flatFoldable_iff_prepend_terminal_turns first leading (w ++ trailing) leftTurns,
      flatFoldable_iff_append_terminal_turns first w trailing rightTurns]
    exact ⟨fun _ => flatFoldable_of_even_descent_valley first k rayL rayR even,
      fun _ => solveWordCached_prepend_turns (solveWordCached_append_turns accepted rightTurns) leftTurns⟩
  · have odd : k % 2 = 1 := by omega
    have blocked : OddTurnValley (leading ++ (w ++ trailing)) :=
      Or.inl ⟨left, right, k, rayL, rayR, odd, List.infix_append' leading w trailing⟩
    exact iff_of_false (by rw [blocked.solveWordCached_eq_false]; decide) (blocked.not_flatFoldable first)

/-- Leading and trailing turns preserve correctness on either traversal
of a ray-bounded descent valley. -/
theorem solveWordCached_iff_flatFoldable_of_descent_valley_core (first : Bool)
    (leading w trailing : List Junction)
    (leftTurns : ∀ j ∈ leading, j = .east ∨ j = .west)
    (rightTurns : ∀ j ∈ trailing, j = .east ∨ j = .west) (valley : RayBoundedDescentValley w) :
    solveWordCached (leading ++ (w ++ trailing)) = true ↔
      FlatFoldable (Assignment.fromJunctions first (leading ++ (w ++ trailing)).get) := by
  obtain ⟨a, b, k, rayL, rayR, reads | reads⟩ := valley
  · subst w
    exact descent_context_correct first leading trailing k rayL rayR leftTurns rightTurns
  · have reverseTurns {v : List Junction} (turns : ∀ j ∈ v, j = .east ∨ j = .west) :
        ∀ j ∈ reverseWord v, j = .east ∨ j = .west := by
      intro j mem
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp mem
      rcases turns t (List.mem_reverse.mp ht) with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    let correct (v : List Junction) :=
      solveWordCached v = true ↔ FlatFoldable (Assignment.fromJunctions first v.get)
    have reversed : correct (reverseWord trailing ++ (reverseWord w ++ reverseWord leading)) := by
      rw [reads]
      exact descent_context_correct first (reverseWord trailing) (reverseWord leading) k rayL rayR
        (reverseTurns rightTurns) (reverseTurns leftTurns)
    rw [← List.append_assoc, ← reverseWord_append, ← reverseWord_append] at reversed
    rw [← solveWordCached_reverseWord (leading ++ (w ++ trailing)),
      flatFoldable_iff_reverseWord first (leading ++ (w ++ trailing))]
    exact reversed

theorem RayBoundedDescentValley.solver_correct {w : List Junction} (valley : RayBoundedDescentValley w)
    (first : Bool) :
    solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  let correct (v : List Junction) :=
    solveWordCached v = true ↔ FlatFoldable (Assignment.fromJunctions first v.get)
  have result : correct ([] ++ (w ++ [])) :=
    solveWordCached_iff_flatFoldable_of_descent_valley_core first [] w [] (by simp) (by simp) valley
  rw [List.nil_append, List.append_nil] at result
  exact result


private def turnChainWord (left right : Junction) (k m : Nat) : List Junction :=
  left :: (List.replicate k .east ++ (List.replicate m .west ++ [right]))

private theorem reverse_turnChainWord {left right : Junction} (k m : Nat)
    (rayL : left.switchWalls = true) (rayR : right.switchWalls = true) :
    reverseWord (turnChainWord left right k m) = turnChainWord right left m k := by
  cases left <;> cases right <;>
    simp_all [turnChainWord, reverseWord, List.map_append, List.map_replicate, Junction.reverseTurn,
      Junction.switchWalls, List.append_assoc]

/-- A ray-bounded chain of descents followed by a chain of ascents. -/
def RayBoundedTurnChains (w : List Junction) : Prop :=
  ∃ (left right : Junction) (k m : Nat), left.switchWalls = true ∧ right.switchWalls = true ∧
    0 < k ∧ 0 < m ∧ w = left :: (List.replicate k .east ++ (List.replicate m .west ++ [right]))

private theorem accepted_and_folded_even (first : Bool) (k m : Nat) {left right : Junction}
    (rayL : left.switchWalls = true) (rayR : right.switchWalls = true) (positive : 0 < m)
    (even : k % 2 = 0) :
    solveWordCached (turnChainWord left right k m) = true ∧
      FlatFoldable (Assignment.fromJunctions first (turnChainWord left right k m).get) :=
  ⟨(AcceptedGap.solveWordCached_iff_diagram _).mpr
    (RayDiagram.exists_check_even_turn_chains k m rayL rayR positive even),
    flatFoldable_of_even_turn_chains first k m rayL rayR positive even⟩

private theorem accepted_and_folded_of_even_chain (first : Bool) (k m : Nat) {left right : Junction}
    (rayL : left.switchWalls = true) (rayR : right.switchWalls = true) (pk : 0 < k) (pm : 0 < m)
    (even : k % 2 = 0 ∨ m % 2 = 0) :
    solveWordCached (turnChainWord left right k m) = true ∧
      FlatFoldable (Assignment.fromJunctions first (turnChainWord left right k m).get) := by
  rcases even with leftEven | rightEven
  · exact accepted_and_folded_even first k m rayL rayR pm leftEven
  · let w := turnChainWord left right k m
    let yes (v : List Junction) :=
      solveWordCached v = true ∧ FlatFoldable (Assignment.fromJunctions first v.get)
    have backward : yes (reverseWord w) := by
      change yes (reverseWord (turnChainWord left right k m))
      rw [reverse_turnChainWord k m rayL rayR]
      exact accepted_and_folded_even first m k rayR rayL pk rightEven
    exact ⟨(solveWordCached_reverseWord w).symm.trans backward.1,
      (flatFoldable_iff_reverseWord first w).mpr backward.2⟩

/-- A ray-bounded descent and ascent valley folds exactly when at least
one of its two nonempty chains has even length. The cached solver returns
the same answer. -/
theorem turn_chain_valley_parity (first : Bool) (k m : Nat) {left right : Junction}
    (rayL : left.switchWalls = true) (rayR : right.switchWalls = true) (pk : 0 < k) (pm : 0 < m) :
    let w := left :: (List.replicate k .east ++ (List.replicate m .west ++ [right]))
    (solveWordCached w = true ↔ k % 2 = 0 ∨ m % 2 = 0) ∧
      (FlatFoldable (Assignment.fromJunctions first w.get) ↔ k % 2 = 0 ∨ m % 2 = 0) := by
  intro w
  by_cases even : k % 2 = 0 ∨ m % 2 = 0
  · obtain ⟨accepted, folded⟩ := accepted_and_folded_of_even_chain first k m rayL rayR pk pm even
    exact ⟨⟨fun _ => even, fun _ => accepted⟩, ⟨fun _ => even, fun _ => folded⟩⟩
  · have odd : OddTurnChains w := ⟨left, right, k, m, rayL, rayR, by omega, by omega, List.infix_refl _⟩
    exact ⟨iff_of_false (by rw [odd.solveWordCached_eq_false]; decide) even,
      iff_of_false (odd.not_flatFoldable first) even⟩

/-- Correctness for a ray-bounded descent and ascent valley extends
through any number of leading and trailing turns. -/
theorem solveWordCached_iff_flatFoldable_of_turn_chains_core (first : Bool)
    (leading w trailing : List Junction)
    (leftTurns : ∀ j ∈ leading, j = .east ∨ j = .west)
    (rightTurns : ∀ j ∈ trailing, j = .east ∨ j = .west) (valley : RayBoundedTurnChains w) :
    solveWordCached (leading ++ (w ++ trailing)) = true ↔
      FlatFoldable (Assignment.fromJunctions first (leading ++ (w ++ trailing)).get) := by
  obtain ⟨left, right, k, m, rayL, rayR, pk, pm, rfl⟩ := valley
  let w := turnChainWord left right k m
  change solveWordCached (leading ++ (w ++ trailing)) = true ↔
    FlatFoldable (Assignment.fromJunctions first (leading ++ (w ++ trailing)).get)
  by_cases even : k % 2 = 0 ∨ m % 2 = 0
  · obtain ⟨accepted, folded⟩ := accepted_and_folded_of_even_chain first k m rayL rayR pk pm even
    rw [flatFoldable_iff_prepend_terminal_turns first leading (w ++ trailing) leftTurns,
      flatFoldable_iff_append_terminal_turns first w trailing rightTurns]
    exact ⟨fun _ => folded,
      fun _ => solveWordCached_prepend_turns (solveWordCached_append_turns accepted rightTurns) leftTurns⟩
  · have odd : OddTurnChains (leading ++ (w ++ trailing)) :=
      ⟨left, right, k, m, rayL, rayR, by omega, by omega, List.infix_append' leading w trailing⟩
    exact iff_of_false (by rw [odd.solveWordCached_eq_false]; decide) (odd.not_flatFoldable first)

theorem RayBoundedTurnChains.solver_correct {w : List Junction} (valley : RayBoundedTurnChains w)
    (first : Bool) : solveWordCached w = true ↔ FlatFoldable (Assignment.fromJunctions first w.get) := by
  obtain ⟨left, right, k, m, rayL, rayR, pk, pm, rfl⟩ := valley
  have parity := turn_chain_valley_parity first k m rayL rayR pk pm
  exact parity.1.trans parity.2.symm

end MapFolding.GluingCandidate
