import MapFolding.ProjectedTerminalPositions
import MapFolding.TerminalDepartureFloor

/-! Reduce an unmarked ascent to the part of the terminal descent beyond its first exit. -/

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching TunnelWallOrder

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

/-- The two entry tunnels, their page, and their common phase inside the ascent. -/
structure TerminalDepartureAlignment {n : Nat} {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder first word) (entry exit : Fin n) : Prop where
  inner : InsideTunnel (wallInterval layout.wallRank entry.succ) (wallInterval layout.wallRank exit.castSucc)
  outer : InsideTunnel (wallInterval layout.wallRank entry.castSucc) (wallInterval layout.wallRank exit.succ)
  page : exit.val%2 = entry.val%2
  innerPhase : tunnelPhase first word entry.succ = tunnelPhase first word exit.castSucc

/-- The terminal departure and floor entry occupy the same folded side
and have nested tunnels with aligned inner phases. -/
theorem terminal_departure_aligns_floor_entry
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last : Ray}
    (layout : TunnelWallOrder first w.get)
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    (terminal : JunctionInterval w.length ending.length)
    {finalEast : Fin w.length} (finalKind : w.get finalEast = .east)
    (outerEnd : pos.d.start + (before ++ [last]).length = finalEast.val)
    (terminalStart : terminal.start = finalEast.val+1)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (ending.get j).junction)
    (departure : TerminalDeparture pos.d terminal layout pos.v) :
    TerminalDepartureAlignment layout suffix.entry (terminal.junction departure.edge) := by
  have adjacent : pos.u.val+1 = pos.v.val := pos.cBeg.symm.trans (by simpa using pos.cEnd)
  obtain ⟨projected⟩ :=
    exists_unmarked_floor_projection pos.d suffix.floor layout pos.readD suffix.reads suffix.balanced
      pos.uKind pos.vKind finalKind suffix.entryAt suffix.finish adjacent pos.dBeg outerEnd
      suffix.inside suffix.outside suffix.begins
  let window := suffix.floor.takePrefix projected.count projected.within
  let followed := terminal.takePrefix departure.edge.val departure.edge.isLt.le
  let edge := terminal.junction departure.edge
  have aRays (j : Fin (before ++ [last]).length) : (w.get (pos.d.junction j)).switchWalls = true := by
    rw [pos.readD]
    cases (before ++ [last]).get j <;> rfl
  have bRays (j : Fin ending.length) : (w.get (terminal.junction j)).switchWalls = true := by
    rw [terminalReads]
    cases ending.get j <;> rfl
  have cRays (j : Fin suffix.rays.length) : (w.get (suffix.floor.junction j)).switchWalls = true := by
    rw [suffix.reads]
    cases suffix.rays.get j <;> rfl
  have allHosts := projected.hosts_inside_ascent aRays pos.vKind pos.dBeg suffix.inside
  have terminalUnder (p : Fin (departure.edge.val+1)) :
      InsideTunnel (wallInterval layout.wallRank (followed.gap p))
        (wallInterval layout.wallRank pos.v.castSucc) :=
    ⟨(allHosts (departure.route.host p)).1.trans (departure.route.contains p).1,
      (departure.route.contains p).2.trans (allHosts (departure.route.host p)).2⟩
  have entryOutside : ¬ InsideTunnel (wallInterval layout.wallRank suffix.entry.castSucc)
      (wallInterval layout.wallRank pos.v.castSucc) := by
    intro held
    have ordered := layout.ordered suffix.entry.castSucc
    have outside := suffix.outside
    cases kind : (w.get suffix.entry).switchWalls <;>
      simp only [kind,wallInterval,InsideTunnel] at held outside <;>
      rcases outside with below | above <;> omega
  have terminalZero : followed.gap 0 = finalEast.succ := Fin.ext terminalStart
  have windowLast : window.gap (Fin.last projected.count) = projected.exit.castSucc := Fin.ext projected.exitAt.symm
  have nearTurn : followed.ContainsGap layout 0 (window.gap (Fin.last projected.count)) := by
    simpa only [ContainsGap,terminalZero,windowLast] using projected.finalInside
  have windowEnd : window.start+projected.count < finalEast.val := by
    have within := projected.within
    have finish := suffix.finish
    have atDescent := pos.dBeg
    change suffix.floor.start+projected.count < finalEast.val
    omega
  have edgePage : edge.val%2 = suffix.entry.val%2 := by
    have onEast := departure.page
    change edge.val%2 = pos.v.val%2 at onEast
    have sides := projected.sameStart
    have starts := pos.dBeg
    have enters := suffix.entryAt
    omega
  have edgeLater : suffix.entry < edge := by
    change suffix.entry.val < terminal.start+departure.edge.val
    have enters := suffix.entryAt
    have before : suffix.floor.start+projected.count < finalEast.val := windowEnd
    omega
  have followedMarked : 0 < departure.edge.val := by
    have len : 0 < (before ++ [last]).length := by simp
    by_contra! notMarked
    have lastZero : (Fin.last departure.edge.val : Fin (departure.edge.val+1)) = 0 :=
      Fin.ext (by simp; omega)
    have endpoints := departure.finish
    rw [lastZero,departure.start] at endpoints
    have impossible := congrArg Fin.val endpoints
    simp only [Fin.val_last,Fin.val_zero] at impossible
    omega
  obtain ⟨low,_,finish⟩ := floor_projects_into_departing_terminal
    departure.route projected.route (by simp) followedMarked aRays
    (fun j => bRays (j.castLE departure.edge.isLt.le)) (fun j => cRays (j.castLE projected.within))
    departure.start projected.starts projected.finishes finalKind outerEnd terminalStart windowEnd
    suffix.entryAt rfl (bRays departure.edge) nearTurn
    (fun p => suffix.inside (p.castLE (Nat.succ_le_succ projected.within))) terminalUnder
    entryOutside departure.outside
  have ⟨inner,outer⟩ := floor_entry_tunnels_under_terminal_departure low finish suffix.entryAt rfl
    (bRays departure.edge) (Fin.ne_of_lt edgeLater).symm edgePage
    (terminalUnder (Fin.last departure.edge.val)) entryOutside
  have hostLast : pos.d.gap (Fin.last (before ++ [last]).length) = finalEast.castSucc :=
    Fin.ext outerEnd
  have entryGap : suffix.floor.gap 0 = suffix.entry.succ := Fin.ext suffix.entryAt
  have terminalLast : followed.gap (Fin.last departure.edge.val) = edge.castSucc := rfl
  have turn : (w.get finalEast).switchWalls = false := by rw [finalKind]; rfl
  have sameFirst : tunnelPhase first w.get (followed.gap 0) =
      tunnelPhase first w.get (pos.d.gap (Fin.last (before ++ [last]).length)) := by
    rw [terminalZero,hostLast,tunnelPhase_succ,turn,Bool.xor_false]
  have parity : departure.edge.val%2 = (before ++ [last]).length%2 := by
    have edgeEast := departure.page
    change (terminal.start+departure.edge.val)%2 = pos.v.val%2 at edgeEast
    have outerStart := pos.dBeg
    omega
  have phase : tunnelPhase first w.get suffix.entry.succ = tunnelPhase first w.get edge.castSucc := by
    have terminalRays (j : Fin departure.edge.val) : (w.get (followed.junction j)).switchWalls = true :=
      bRays (j.castLE departure.edge.isLt.le)
    rw [← entryGap, ← terminalLast, RayProjection.phase_along_ray_run followed terminalRays,
      sameFirst, RayProjection.phase_along_ray_run pos.d aRays, projected.phase]
    simp only [Fin.val_last,parity,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  exact ⟨inner,outer,edgePage,phase⟩

/-- The terminal departure contains the floor entry. When the floor
enters through a ray, the terminal departure has the same label. -/
theorem terminal_departure_matches_floor_entry
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last : Ray}
    (layout : TunnelWallOrder first w.get)
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    (terminal : JunctionInterval w.length ending.length)
    {finalEast : Fin w.length} (finalKind : w.get finalEast = .east)
    (outerEnd : pos.d.start + (before ++ [last]).length = finalEast.val)
    (terminalStart : terminal.start = finalEast.val+1)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (ending.get j).junction)
    (departure : TerminalDeparture pos.d terminal layout pos.v) :
    InsideTunnel (wallInterval layout.wallRank suffix.entry.castSucc)
      (wallInterval layout.wallRank (terminal.junction departure.edge).succ) ∧
    ((w.get suffix.entry).switchWalls = true → w.get suffix.entry = w.get (terminal.junction departure.edge)) := by
  have aligned := terminal_departure_aligns_floor_entry layout pos suffix terminal
    finalKind outerEnd terminalStart terminalReads departure
  refine ⟨aligned.outer, fun ray => ?_⟩
  have terminalRay : (w.get (terminal.junction departure.edge)).switchWalls = true := by
    rw [terminalReads]
    cases ending.get departure.edge <;> rfl
  exact ray_label_eq_of_reversed_nested_tunnels layout ray terminalRay aligned.innerPhase aligned.inner aligned.outer

end MapFolding.GluingCandidate
