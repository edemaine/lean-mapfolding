import MapFolding.NestedFloorDescent
import MapFolding.ProjectedTerminalWindow

/-! Extract the floor-window matches for a positioned unmarked ascent. -/

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching

/-- Use the floor suffix for a positioned valley and a full terminal
projection to construct the checked floor window. -/
theorem descentWithinFloorWindow_of_projected_positions
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last : Ray}
    (layout : TunnelWallOrder first w.get)
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    (terminal : JunctionInterval w.length ending.length)
    (route : pos.d.RayProjection terminal layout)
    (routeStart : route.host 0 = Fin.last (before ++ [last]).length)
    {finalEast : Fin w.length} (finalKind : w.get finalEast = .east)
    (outerEnd : pos.d.start + (before ++ [last]).length = finalEast.val)
    (terminalStart : terminal.start = finalEast.val+1)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (ending.get j).junction)
    (markedEnding : ending ≠ [])
    (read : w = valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
      valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending) :
    DescentWithinFloorWindow w := by
  have adjacent : pos.u.val+1 = pos.v.val := pos.cBeg.symm.trans (by simpa using pos.cEnd)
  obtain ⟨projected⟩ :=
    exists_unmarked_floor_projection pos.d suffix.floor layout pos.readD suffix.reads suffix.balanced
      pos.uKind pos.vKind finalKind suffix.entryAt suffix.finish adjacent pos.dBeg outerEnd
      suffix.inside suffix.outside suffix.begins
  obtain ⟨covered,rest,beyond,copied,remaining,cut,floorSplit,rightSplit,fit,copyFit,restFit,ascentBalance⟩ :=
    terminal_window_of_full_projection pos.d suffix.floor terminal layout pos.readD suffix.reads terminalReads
      suffix.balanced pos.vKind finalKind suffix.entryAt (by have := suffix.finish; omega)
      pos.dBeg outerEnd terminalStart (by simp) (List.length_pos_of_ne_nil markedEnding)
      suffix.inside suffix.outside projected route routeStart
  refine ⟨left,suffix.prefixRays,covered,rest,beyond,[],copied,remaining,ending,?_,markedEnding,fit,
    ?_,cut,copyFit,restFit⟩
  · have wholeFloor := suffix.split.symm.trans (congrArg (suffix.prefixRays ++ ·) floorSplit)
    have wordEq := congrArg₂ (fun b d : List Ray =>
      valleyLabels left ++ [Junction.east] ++ valleyLabels b ++ [Junction.west,Junction.east] ++
        valleyLabels d ++ [Junction.east] ++ valleyLabels ending) wholeFloor rightSplit
    exact read.trans (by simpa [valleyLabels,List.append_assoc] using wordEq)
  · exact .done (by simpa only [← rightSplit,List.reverse_nil,Int.add_zero] using ascentBalance)

end MapFolding.GluingCandidate
