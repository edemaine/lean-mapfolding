import MapFolding.EnumeratedRayWords
import MapFolding.FiveRayCertificates

/-! The finite classification of reduced five-ray words. -/

namespace MapFolding.GluingCandidate.EnumeratedRayWords

open List

def fiveWord (a b c d : Fin 4) (r s t u : Bool) : List Junction :=
  .north :: afterRays [(a,r), (b,s), (c,t), (d,u)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem five_rays_classified : ∀ (a b c d : Fin 4) (r s t u : Bool),
    let w := fiveWord a b c d r s t u
    [.east, .west] <+ w → 3 < (w.filter (fun j => !j.switchWalls)).length → ¬ DoubleDescentFourTurns w →
    fiveRayCertified w (fiveRayChoice a b c d r s t u) = true := by
  simp only [DoubleDescentFourTurns]
  intro a b
  rcases fin_four_cases a with rfl | rfl | rfl | rfl <;>
    rcases fin_four_cases b with rfl | rfl | rfl | rfl
  all_goals decide +kernel

end MapFolding.GluingCandidate.EnumeratedRayWords
