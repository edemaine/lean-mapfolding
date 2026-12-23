import MapFolding.ReturnBridgeRuns

/-! Clear opening-return shortcuts when the retained runs alternate. -/

namespace MapFolding.GluingCandidate

open JunctionInterval TunnelWallOrder RayMatching AlternatingRayContraction

/-- When the retained opening prefix and terminal tail alternate through
their boundary rays, an opening return always contracts to a shorter fold. -/
theorem opening_return_shortens_of_alternating_ends
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last : Ray}
    {layout : TunnelWallOrder first w.get}
    (read : w = valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++
      [Junction.west,Junction.east] ++ valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending)
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    (terminal : JunctionInterval w.length ending.length)
    {finalEast : Fin w.length} (finalKind : w.get finalEast = Junction.east)
    (outerEnd : pos.d.start+(before ++ [last]).length = finalEast.val)
    (terminalStart : terminal.start = finalEast.val+1)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (ending.get j).junction)
    (departure : TerminalDeparture pos.d terminal layout pos.v)
    (intervals : TerminalExteriorIntervals (word := w.get) suffix.entry terminal departure.edge suffix.prefixRays)
    (floorProjection : (reverseRayRun intervals.tailRays intervals.tail).RayProjection
      (reverseRayRun intervals.priorRays intervals.prior) layout.reverse)
    (start : floorProjection.host 0 = Fin.last intervals.tailRays.reverse.length)
    (short : ∀ p, floorProjection.host p ≠ 0)
    (j : Fin left.reverse.length)
    (openingProjection : (reverseRayRun intervals.tailRays intervals.tail).RayProjection
      ((reverseRayRun left pos.a).takePrefix j.val j.isLt.le) layout.reverse)
    (joinHost : floorProjection.host (Fin.last intervals.priorRays.reverse.length) = openingProjection.host 0)
    (finish : openingProjection.host (Fin.last j.val) = Fin.last intervals.tailRays.reverse.length)
    (exitPage : (terminal.junction departure.edge).rev.val%2 = ((reverseRayRun left pos.a).junction j).val%2)
    (leaves : ¬ (reverseRayRun intervals.tailRays intervals.tail).ContainsGap layout.reverse
      (Fin.last intervals.tailRays.reverse.length) ((reverseRayRun left pos.a).junction j).succ)
    (openingAlternates : AlternatingRun w.get 0 (((reverseRayRun left pos.a).junction j).rev.val+1))
    (terminalAlternates : AlternatingRun w.get (terminal.junction departure.edge).val
      (w.length-(terminal.junction departure.edge).val)) :
    let cut := ((reverseRayRun left pos.a).junction j).rev
    let equal := balance intervals.priorRays = balance (left.reverse.take j.val)
    let turn := if equal then Junction.east else Junction.west
    let reduced := w.take cut.val ++ turn :: w.drop (suffix.entry.val+1)
    reduced.length < w.length ∧ FlatFoldable (Assignment.fromJunctions first reduced.get) ∧
      (equal → (MatchedTerminalDeparture reduced ∨ DescentWithinFloorWindow reduced) →
        MatchedTerminalDeparture w ∨ DescentWithinFloorWindow w) := by
  rcases opening_return_shortens_or_has_crossing_ray read pos suffix terminal finalKind outerEnd terminalStart
    terminalReads departure intervals floorProjection start short j openingProjection joinHost finish exitPage
    leaves with reduced | ⟨k,retained,_,_,_,bridge,_,_,_⟩
  · exact ⟨reduced.1,reduced.2.1,reduced.2.2.1⟩
  let exit := (reverseRayRun left pos.a).junction j
  let cut := exit.rev
  let edge := terminal.junction departure.edge
  exfalso
  rcases retained with opening | tail
  · have depRay : (w.get edge).switchWalls = true := by
      rw [terminalReads]
      cases ending.get departure.edge <;> rfl
    have later : pos.e.val < terminal.start := by
      have floorStart := pos.bBeg
      have floorEnd := pos.bEnd
      have ascentStart := pos.cBeg
      have ascend := pos.cEnd
      have descentStart := pos.dBeg
      omega
    have aligned := terminal_departure_aligns_floor_entry layout pos suffix terminal finalKind outerEnd
      terminalStart terminalReads departure
    have entryRay : (w.get suffix.entry).switchWalls = true :=
      (floor_entry_is_ray_iff_exterior_nonempty pos suffix).mpr (by simp [intervals.prefixRead])
    have cutJoins := opening_exit_joins_departure pos suffix intervals later entryRay depRay aligned j
      exitPage (finish ▸ openingProjection.contains (Fin.last j.val)) leaves
    exact openingAlternates.no_two_bridges (Nat.zero_le _) opening
      (by omega : cut.val < 0+(cut.val+1)) depRay bridge cutJoins
  · have bound : k.val < edge.val+(w.length-edge.val) := by
      have kFits := k.isLt
      have edgeFits := edge.isLt
      omega
    exact terminalAlternates.no_bridge_back tail bound bridge

end MapFolding.GluingCandidate
