import MapFolding.TunnelWalls
import Mathlib.Data.Fin.VecNotation

/-! Turn blocks used in the finite ray classifications. -/

namespace MapFolding.GluingCandidate

/-- The four-turn families with a double descent followed by a double
ascent or an ascent and descent, including the reversed traversal. -/
def DoubleDescentFourTurns (w : List Junction) : Prop :=
  let turns := w.filter (fun j => !j.switchWalls)
  turns = [.east, .east, .west, .west] ∨
    turns = [.east, .east, .west, .east] ∨
    turns = [.west, .east, .west, .west]

end MapFolding.GluingCandidate

namespace MapFolding.GluingCandidate.EnumeratedRayWords

def turnBlock (i : Fin 4) : List Junction := ![[], [.east], [.west], [.west, .east]] i

def rayLabel (north : Bool) : Junction := if north then .north else .south

def afterRays (blocks : List (Fin 4 × Bool)) : List Junction :=
  blocks.flatMap fun (turns, north) => turnBlock turns ++ [rayLabel north]

theorem fin_four_cases (a : Fin 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  have cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  exact cases a

end MapFolding.GluingCandidate.EnumeratedRayWords
