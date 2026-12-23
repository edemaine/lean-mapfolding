import MapFolding.EnumeratedRayWords
import MapFolding.SixRayFourTurnCertificates

/-! The finite classification of reduced six-ray words with four turns. -/

namespace MapFolding.GluingCandidate.EnumeratedRayWords

open List

def remainingFourTurns (turns : List Junction) : Prop :=
  turns ∈ [[.east, .east, .east, .west], [.east, .west, .east, .east],
    [.east, .west, .east, .west], [.east, .west, .west, .west],
    [.west, .east, .west, .east], [.west, .west, .east, .west]]

def sixFourTurnWord (shape : Fin 90) (a b c d e : Bool) : List Junction :=
  .north :: afterRays ((sixFourTurnBlocks shape).zip [a, b, c, d, e])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem six_four_turn_blocks_cover : ∀ (a b c d e : Fin 4),
    remainingFourTurns ([a, b, c, d, e].flatMap turnBlock) →
    ∃ shape : Fin 90, sixFourTurnBlocks shape = [a, b, c, d, e] := by
  unfold remainingFourTurns
  intro a b
  rcases fin_four_cases a with rfl | rfl | rfl | rfl <;>
    rcases fin_four_cases b with rfl | rfl | rfl | rfl
  all_goals decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem six_four_turn_classified : ∀ (shape : Fin 90) (a b c d e : Bool),
    sixFourTurnCertified (sixFourTurnWord shape a b c d e) (sixFourTurnChoice shape a b c d e) = true := by
  intro shape a b c
  cases a <;> cases b <;> cases c <;> revert shape
  all_goals decide +kernel

end MapFolding.GluingCandidate.EnumeratedRayWords
