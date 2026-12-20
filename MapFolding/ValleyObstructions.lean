import MapFolding.AlternatingValleys
import MapFolding.DescentAfterValley
import MapFolding.MarkedValley
import MapFolding.OddValley

namespace MapFolding.GluingCandidate

/-- The valley patterns that both the stack model and the cached
search have been proved to reject. -/
def KnownValleyObstruction (w : List Junction) : Prop :=
  OddTurnValley w ∨ RayBoundedAlternatingValleys w ∨ ValleyWithoutAlignedRays w ∨
    ExtendedMismatchedValley w ∨ DescentsAfterValley w ∨ OddTurnChains w ∨ SingleRayValleyWithTwoRaysEachEnd w

theorem KnownValleyObstruction.not_flatFoldable {w : List Junction}
    (bad : KnownValleyObstruction w) (first : Bool) :
    ¬ FlatFoldable (Assignment.fromJunctions first w.get) := by
  rcases bad with bad | bad | bad | bad | bad | bad | bad <;> exact bad.not_flatFoldable first

theorem KnownValleyObstruction.solveWordCached_eq_false {w : List Junction}
    (bad : KnownValleyObstruction w) : solveWordCached w = false := by
  rcases bad with bad | bad | bad | bad | bad | bad | bad <;> exact bad.solveWordCached_eq_false

end MapFolding.GluingCandidate
