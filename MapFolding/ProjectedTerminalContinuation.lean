import MapFolding.TerminalDepartureWindow
import MapFolding.CopiedTerminalDeparture
import MapFolding.TerminalTailMatching

/-! Continue a terminal descent across a projected exterior floor. -/

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching TunnelWallOrder

/-- The floor entry and the projected terminal tail give a single
anchored match against the exterior floor. -/
theorem arrangable_of_projected_terminal_continuation
    {w : List Junction} {first : Bool} {left floor before ending priorRays tailRays : List Ray}
    {last label : Ray}
    (layout : TunnelWallOrder first w.get)
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    (terminal : JunctionInterval w.length ending.length)
    {finalEast : Fin w.length} (finalKind : w.get finalEast = .east)
    (outerEnd : pos.d.start+(before ++ [last]).length = finalEast.val)
    (terminalStart : terminal.start = finalEast.val+1)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (ending.get j).junction)
    (departure : TerminalDeparture pos.d terminal layout pos.v)
    (entryRay : (w.get suffix.entry).switchWalls = true)
    (prefixRead : suffix.prefixRays = priorRays ++ [label])
    (prior : JunctionInterval w.length priorRays.length)
    (tail : JunctionInterval w.length tailRays.length)
    (priorAt : prior.start+priorRays.length = suffix.entry.val)
    (tailAt : tail.start = (terminal.junction departure.edge).val+1)
    (priorReads : ∀ j, w.get (prior.junction j) = (priorRays.get j).junction)
    (tailReads : ∀ j, w.get (tail.junction j) = (tailRays.get j).junction)
    (reaches : (reverseRayRun tailRays tail).ReachesFarEnd (reverseRayRun priorRays prior) layout.reverse) :
    Arrangable 0 (balance priorRays - balance tailRays) (label :: tailRays) suffix.prefixRays.reverse := by
  have aligned := terminal_departure_aligns_floor_entry layout pos suffix terminal finalKind
    outerEnd terminalStart terminalReads departure
  have exits : (w.get (terminal.junction departure.edge)).switchWalls = true := by
    rw [terminalReads]
    cases ending.get departure.edge <;> rfl
  have tailFit := arrangable_of_reversed_tail_projection tail prior layout tailReads priorReads
    tailAt priorAt entryRay exits aligned.page aligned.inner aligned.innerPhase reaches
  show Arrangable 0 (balance priorRays - balance tailRays) (label :: tailRays) suffix.prefixRays.reverse
  rw [prefixRead,List.reverse_append,List.reverse_singleton,List.singleton_append]
  exact .matchRay (gap := []) rfl tailFit

/-- Once the terminal ray has left a copied descent, the backward
projection of the remaining exterior floor gives the extension match if
it reaches the terminal end. -/
theorem solveWordCached_of_copied_terminal_and_projected_extension
    {w : List Junction} {first : Bool} {left floor before ending priorRays tailRays : List Ray}
    {last label : Ray}
    (layout : TunnelWallOrder first w.get)
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    (terminal : JunctionInterval w.length ending.length)
    {finalEast : Fin w.length} (finalKind : w.get finalEast = .east)
    (outerEnd : pos.d.start+(before ++ [last]).length = finalEast.val)
    (terminalStart : terminal.start = finalEast.val+1)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (ending.get j).junction)
    (departure : TerminalDeparture pos.d terminal layout pos.v)
    (entryRay : (w.get suffix.entry).switchWalls = true)
    (copies : ending = (before ++ [last]).reverse ++ label :: tailRays)
    (prefixRead : suffix.prefixRays = priorRays ++ [label])
    (prior : JunctionInterval w.length priorRays.length)
    (tail : JunctionInterval w.length tailRays.length)
    (priorAt : prior.start+priorRays.length = suffix.entry.val)
    (tailAt : tail.start = (terminal.junction departure.edge).val+1)
    (priorReads : ∀ j, w.get (prior.junction j) = (priorRays.get j).junction)
    (tailReads : ∀ j, w.get (tail.junction j) = (tailRays.get j).junction)
    (reaches : (reverseRayRun tailRays tail).ReachesFarEnd (reverseRayRun priorRays prior) layout.reverse)
    (read : w = valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
      valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending) :
    solveWordCached w = true := by
  have fit := arrangable_of_projected_terminal_continuation layout pos suffix terminal finalKind
    outerEnd terminalStart terminalReads departure entryRay prefixRead prior tail priorAt tailAt priorReads tailReads reaches
  exact solveWordCached_of_copied_terminal_and_extension pos suffix (by simp) fit copies read

/-- A projected exterior continuation and the floor window before the
departure supply the entire checked terminal descent. -/
theorem solveWordCached_of_departure_and_projected_extension
    {w : List Junction} {first : Bool} {left floor before ending priorRays tailRays : List Ray}
    {last label : Ray}
    (layout : TunnelWallOrder first w.get)
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    (terminal : JunctionInterval w.length ending.length)
    {finalEast : Fin w.length} (finalKind : w.get finalEast = .east)
    (outerEnd : pos.d.start+(before ++ [last]).length = finalEast.val)
    (terminalStart : terminal.start = finalEast.val+1)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (ending.get j).junction)
    (departure : TerminalDeparture pos.d terminal layout pos.v)
    (entryRay : (w.get suffix.entry).switchWalls = true)
    (continues : ending.drop departure.edge.val = label :: tailRays)
    (prefixRead : suffix.prefixRays = priorRays ++ [label])
    (prior : JunctionInterval w.length priorRays.length)
    (tail : JunctionInterval w.length tailRays.length)
    (priorAt : prior.start+priorRays.length = suffix.entry.val)
    (tailAt : tail.start = (terminal.junction departure.edge).val+1)
    (priorReads : ∀ j, w.get (prior.junction j) = (priorRays.get j).junction)
    (tailReads : ∀ j, w.get (tail.junction j) = (tailRays.get j).junction)
    (reaches : (reverseRayRun tailRays tail).ReachesFarEnd (reverseRayRun priorRays prior) layout.reverse)
    (read : w = valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
      valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending) :
    solveWordCached w = true := by
  have fit := arrangable_of_projected_terminal_continuation layout pos suffix terminal finalKind
    outerEnd terminalStart terminalReads departure entryRay prefixRead prior tail priorAt tailAt priorReads tailReads reaches
  exact solveWordCached_of_departure_with_matched_extension layout pos suffix terminal finalKind
    outerEnd terminalStart terminalReads departure (continues.symm ▸ fit) read

end MapFolding.GluingCandidate
