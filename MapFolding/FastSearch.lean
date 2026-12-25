import MapFolding.AssignmentCost
import MapFolding.TunnelWalls

/-! Simplify the compass word before building the gluing tables.
This module contains only the executable operations and their data.
The proofs use the geometric characterizations in FastCorrectness. -/

namespace MapFolding.GluingCandidate

namespace Preprocess

/-- The stack holds the reduced suffix. Only a pair of equal turns
cancels. A ray always starts a new stack entry. -/
def push (j : Junction) (stack : List Junction) : List Junction :=
  match stack with
  | [] => [j]
  | k :: t => if !j.switchWalls && j == k then t else j :: k :: t

def cancel (w : List Junction) : List Junction := w.foldr push []

def dropTurns (w : List Junction) : List Junction :=
  w.dropWhile (fun j => !j.switchWalls)

/-- Keep exactly the interval from the first ray to the last ray. -/
def trim (w : List Junction) : List Junction :=
  (dropTurns (dropTurns w).reverse).reverse

def core (w : List Junction) : List Junction := trim (cancel w)

/-- Four bits summarize a suffix. The last two distinguish EW as
a consecutive pair from E followed anywhere later by W. -/
structure Summary where
  startsWest : Bool := false
  hasWest : Bool := false
  adjacent : Bool := false
  valley : Bool := false
  deriving Repr

def note (j : Junction) (s : Summary) : Summary :=
  { startsWest := j == .west
    hasWest := j == .west || s.hasWest
    adjacent := (j == .east && s.startsWest) || s.adjacent
    valley := (j == .east && s.hasWest) || s.valley }

def scan (w : List Junction) : Summary := w.foldr note {}

def search (w : List Junction) : Bool :=
  let s := scan w
  if s.adjacent then false
  else if s.valley then solveWordCached w
  else true

end Preprocess

/-- Use the full cached search only for a reduced core with a
nonconsecutive E before W and no adjacent EW. -/
def solveWordFast (w : List Junction) : Bool :=
  Preprocess.search (Preprocess.core w)

def solveAssignmentFast {n : Nat} (mv : Assignment (n + 1)) : Bool :=
  (mv.junctions.map solveWordFast).getD false

end MapFolding.GluingCandidate
