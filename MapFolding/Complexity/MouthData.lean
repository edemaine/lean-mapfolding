import MapFolding.Complexity.Local
import MapFolding.Complexity.Stations
import MapFolding.Complexity.Transitions

/-! A mouth used by the strip and cap tests. The balance offset is
carried by the endpoint state, so only direction and gaps are needed. -/

namespace MapFolding.GluingCandidate
open RayMatching Turing.MultiTapeTM

abbrev MouthData := Bool × (Bool × Nat) × (Bool × Nat)
def encGapData := encProd encBool encUnary
def encMouthData := encProd encBool (encProd encGapData encGapData)
def encEndData := encProd encBool encGapState

def gapData {n : Nat} (g : Option (Fin (n+1))) : Bool × Nat :=
  (g.isSome, (g.map Fin.val).getD 0)

def mouthData {n : Nat} (m : Mouth n) : MouthData :=
  (m.rightward, gapData m.upper, gapData m.lower)

def endData (s : Option GapState) : Bool × GapState :=
  (s.isSome, s.getD GapState.initial)

def optMouth {n : Nat} (m : Option (Mouth n)) : Bool × MouthData :=
  (m.isSome, (m.map mouthData).getD (false,(false,0),(false,0)))

end MapFolding.GluingCandidate
