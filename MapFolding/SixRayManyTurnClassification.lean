import MapFolding.EnumeratedRayWords
import MapFolding.SixRayManyTurnCertificates
import MapFolding.SixRayManyTurnFactors

/-! The finite classification of reduced six-ray words with at least five turns. -/

namespace MapFolding.GluingCandidate.EnumeratedRayWords

open List

def sixManyTurnCertified (w : List Junction) (choice : Nat) : Bool :=
  let code := choice / 2
  if choice % 2 = 0 then sixFourTurnCertified w code
  else rayWordCertified sixManyTurnDiagram
    (fun i => (sixManyTurnFactor i).map fun c => ⟨c.val, c.property⟩) w code

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem six_many_turn_classified (a b : Fin 4) :
    ∀ (c d e : Fin 4) (p q r s t : Bool),
      4 < ([a, b, c, d, e].flatMap turnBlock).length →
      [.east, .west] <+ ([a, b, c, d, e].flatMap turnBlock) →
      sixManyTurnCertified (.north :: afterRays [(a, p), (b, q), (c, r), (d, s), (e, t)])
        (sixManyTurnChoice a b c d e p q r s t) = true := by
  rcases fin_four_cases a with rfl | rfl | rfl | rfl <;>
    rcases fin_four_cases b with rfl | rfl | rfl | rfl
  all_goals intro c
  all_goals rcases fin_four_cases c with rfl | rfl | rfl | rfl
  all_goals decide +kernel

end MapFolding.GluingCandidate.EnumeratedRayWords
