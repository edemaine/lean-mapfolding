import MapFolding.ProjectedTerminalPositions
import MapFolding.TerminalDeparture

/-! Reduce an unmarked ascent to the part of the terminal descent beyond its first exit. -/

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching

/-- After the floor suffix has been located, the solver accepts the valley
or there is a terminal departure after the entire preceding descent has
been matched. -/
theorem solveWordCached_or_terminal_departure_of_unmarked_ascent
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last : Ray}
    (layout : TunnelWallOrder first w.get)
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    (terminal : JunctionInterval w.length ending.length)
    {finalEast : Fin w.length} (finalKind : w.get finalEast = .east)
    (outerEnd : pos.d.start + (before ++ [last]).length = finalEast.val)
    (terminalStart : terminal.start = finalEast.val+1)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (ending.get j).junction)
    (markedEnding : ending ≠ [])
    (read : w = valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
      valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending) :
    solveWordCached w = true ∨ Nonempty (TerminalDeparture pos.d terminal layout pos.v) := by
  rcases terminal_projection_or_departure pos.d terminal layout pos.readD terminalReads
      (by simp) pos.vKind finalKind pos.dBeg outerEnd terminalStart with ⟨route,start⟩ | departure
  · exact Or.inl (descentWithinFloorWindow_of_projected_positions layout pos suffix terminal route start
      finalKind outerEnd terminalStart terminalReads markedEnding read).accepted
  · exact Or.inr departure

end MapFolding.GluingCandidate
