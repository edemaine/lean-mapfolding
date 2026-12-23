import MapFolding.ExteriorTerminalProjection
import MapFolding.TerminalTailPrefixMatch

/-! The terminal prefix certified when the exterior floor runs out of rays. -/

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching TunnelWallOrder

/-- If the projection uses the whole floor before reaching the end of the
terminal run, the part through the last visited host has a matched
terminal departure. At least one terminal ray lies beyond that prefix. -/
theorem matched_prefix_of_exhausted_exterior_floor
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last : Ray}
    (layout : TunnelWallOrder first w.get)
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    (terminal : JunctionInterval w.length ending.length)
    {finalEast : Fin w.length} (finalKind : w.get finalEast = .east)
    (outerEnd : pos.d.start+(before ++ [last]).length = finalEast.val)
    (terminalStart : terminal.start = finalEast.val+1)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (ending.get j).junction)
    (departure : TerminalDeparture pos.d terminal layout pos.v)
    (intervals : TerminalExteriorIntervals (word := w.get) suffix.entry terminal departure.edge suffix.prefixRays)
    (route : (reverseRayRun intervals.tailRays intervals.tail).RayProjection
      (reverseRayRun intervals.priorRays intervals.prior) layout.reverse)
    (start : route.host 0 = Fin.last intervals.tailRays.reverse.length)
    (short : ∀ p, route.host p ≠ 0) :
    ∃ kept rest : List Ray, ending = kept ++ rest ∧ rest ≠ [] ∧
      MatchedTerminalDeparture
        (valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
          valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels kept) := by
  have entryRay : (w.get suffix.entry).switchWalls = true := by
    apply (floor_entry_is_ray_iff_exterior_nonempty pos suffix).mpr
    simp [intervals.prefixRead]
  have departureRay : (w.get (terminal.junction departure.edge)).switchWalls = true := by
    rw [terminalReads]
    cases ending.get departure.edge <;> rfl
  have aligned := terminal_departure_aligns_floor_entry layout pos suffix terminal finalKind outerEnd
    terminalStart terminalReads departure
  obtain ⟨matched,rest,tailRead,nonempty,fit⟩ := arrangable_of_reversed_tail_prefix
    intervals.tail intervals.prior layout intervals.tailReads intervals.priorReads intervals.tailAt intervals.priorAt
    entryRay departureRay aligned.page aligned.inner aligned.innerPhase route start short
  obtain ⟨window,beyond,floorRead,followedWindow,followedCopy,ascentBalance⟩ :=
    terminal_departure_has_floor_window layout pos suffix terminal finalKind outerEnd terminalStart terminalReads departure
  let followed := ending.take departure.edge.val
  let extend := intervals.label :: matched
  have followedMarked : followed ≠ [] := by
    intro empty
    have zero := congrArg List.length empty
    change (ending.take departure.edge.val).length = [].length at zero
    rw [List.length_take_of_le departure.edge.isLt.le,List.length_nil] at zero
    have atStart : (Fin.last departure.edge.val : Fin (departure.edge.val+1)) = 0 := Fin.ext zero
    have finish := departure.finish
    rw [atStart,departure.start] at finish
    have lengths := congrArg Fin.val finish
    simp only [Fin.val_last,Fin.val_zero,List.length_append,List.length_singleton] at lengths
    omega
  have reversedFloor : suffix.prefixRays.reverse = intervals.label :: intervals.priorRays.reverse := by
    simp only [intervals.prefixRead,List.reverse_append,List.reverse_singleton,List.singleton_append]
  have continuation : Arrangable 0 (balance intervals.priorRays - balance matched) extend suffix.prefixRays.reverse :=
    (congrArg (Arrangable 0 (balance intervals.priorRays - balance matched) extend) reversedFloor).mpr
      (.matchRay (gap := []) rfl fit)
  have split : ending = (followed ++ extend) ++ rest := by
    have readTail : ending.drop departure.edge.val = extend ++ rest := by
      rw [intervals.continues,tailRead]
      rfl
    rw [List.append_assoc,← readTail]
    exact (List.take_append_drop _ _).symm
  have wordFloor : suffix.prefixRays ++ (window.reverse ++ beyond) = floor :=
    (congrArg (suffix.prefixRays ++ ·) floorRead).symm.trans suffix.split
  refine ⟨followed ++ extend,rest,split,nonempty,?_⟩
  refine ⟨left,suffix.prefixRays,window,beyond,[],before ++ [last],followed,extend,
    followedMarked,by simp [extend],?_,followedWindow,followedCopy,?_,_,continuation⟩
  · simp only [wordFloor,show valleyLabels [] = [] from rfl,List.nil_append,List.cons_append,List.append_assoc]
  · exact .done (by simpa [balance] using ascentBalance)

end MapFolding.GluingCandidate
