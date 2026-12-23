import MapFolding.TerminalWindowReversal
import MapFolding.TerminalDescentProjection

/-! Recover a floor window when all terminal tunnels project through the first descent. -/

namespace MapFolding.JunctionInterval

open RayMatching StackAssembly TunnelWallOrder RayProjection

/-- The floor projection visits all tunnels of the preceding descent
inside the unmarked ascent's outer tunnel. -/
theorem UnmarkedFloorProjection.hosts_inside_ascent
    {w : List Junction} {first : Bool} {a b : Nat}
    {outer : JunctionInterval w.length a} {floor : JunctionInterval w.length b}
    {layout : TunnelWallOrder first w.get} {finalEast east : Fin w.length}
    (projection : UnmarkedFloorProjection outer floor layout finalEast)
    (aRays : ∀ j, (w.get (outer.junction j)).switchWalls = true)
    (eastKind : w.get east = .east) (outerStart : outer.start = east.val+1)
    (inside : ∀ p, InsideTunnel (wallInterval layout.wallRank (floor.gap p))
      (wallInterval layout.wallRank east.castSucc)) :
    ∀ p, InsideTunnel (wallInterval layout.wallRank (outer.gap p))
      (wallInterval layout.wallRank east.castSucc) := by
  have roofFirst : InsideTunnel (wallInterval layout.wallRank (outer.gap 0))
      (wallInterval layout.wallRank east.castSucc) := by
    have port : outer.gap 0 = east.succ := Fin.ext (by change outer.start+0 = east.val+1; exact outerStart)
    have turn : (w.get east).switchWalls = false := by rw [eastKind]; rfl
    rw [port]
    simpa only [turnInner,turnOuter,eastKind,ite_true] using layout.turn_inner_inside east turn
  apply projection.route.all_hosts_enclosed aRays projection.starts projection.finishes
    (fun p => inside (p.castLE (Nat.succ_le_succ projection.within))) roofFirst
  intro p same
  have columns := congrArg Fin.val same
  change outer.start+p.val = east.val at columns
  omega

/-- A terminal ray run that projects throughout the first descent has
three matches in the balanced floor window. -/
theorem terminal_window_of_full_projection
    {w : List Junction} {first : Bool} {right floorRays ending : List Ray}
    (outer : JunctionInterval w.length right.length)
    (floor : JunctionInterval w.length floorRays.length)
    (terminal : JunctionInterval w.length ending.length)
    (layout : TunnelWallOrder first w.get)
    (outerReads : ∀ j, w.get (outer.junction j) = (right.get j).junction)
    (floorReads : ∀ j, w.get (floor.junction j) = (floorRays.get j).junction)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (ending.get j).junction)
    (floorBalance : balance floorRays = 0)
    {entry east finalEast : Fin w.length}
    (eastKind : w.get east = .east) (finalKind : w.get finalEast = .east)
    (starts : floor.start = entry.val+1)
    (beforeDescent : floor.start+floorRays.length ≤ east.val)
    (outerStart : outer.start = east.val+1) (outerEnd : outer.start+right.length = finalEast.val)
    (terminalStart : terminal.start = finalEast.val+1)
    (marked : 0 < right.length) (markedEnding : 0 < ending.length)
    (inside : ∀ p, InsideTunnel (wallInterval layout.wallRank (floor.gap p))
      (wallInterval layout.wallRank east.castSucc))
    (outside : (layout.wallRank ((w.get entry).switchWalls,entry.castSucc)).val <
        (wallInterval layout.wallRank east.castSucc).1 ∨
      (wallInterval layout.wallRank east.castSucc).2 <
        (layout.wallRank ((w.get entry).switchWalls,entry.castSucc)).val)
    (projected : UnmarkedFloorProjection outer floor layout finalEast)
    (terminalRoute : outer.RayProjection terminal layout)
    (terminalBegins : terminalRoute.host 0 = Fin.last right.length) :
    ∃ covered rest beyond copied remaining cut,
      floorRays = (covered ++ rest).reverse ++ beyond ∧
      right = (copied ++ remaining).reverse ∧
      Arrangable 0 0 ending covered ∧ Arrangable 0 cut copied ending ∧
      Arrangable (-cut) 0 remaining rest ∧ balance (right ++ beyond) = 0 := by
  have aRays (j : Fin right.length) : (w.get (outer.junction j)).switchWalls = true := by
    rw [outerReads j]
    cases right.get j <;> rfl
  have bRays (j : Fin floorRays.length) : (w.get (floor.junction j)).switchWalls = true := by
    rw [floorReads j]
    cases floorRays.get j <;> rfl
  have roofAll := projected.hosts_inside_ascent aRays eastKind outerStart inside
  obtain ⟨k,within,route,atStart,atFinish,exit,exitAt,exitPage,exitWalls,exitInside,sameStart,phase,exposed⟩ :=
    projected
  have endsPage : (outer.start+right.length)%2 = exit.val%2 := by rw [outerEnd,exitPage]
  have prefixBalance := balance_take_of_forward_projection_at_exterior_end outer floor layout
    outerReads floorReads sameStart phase route atStart atFinish exposed exitAt.symm
    endsPage exitWalls
  have prefixSize : k = (floorRays.take k).length := (List.length_take_of_le within).symm
  generalize prefixEq : floorRays.take k = window at prefixSize
  subst k
  let clipped := floor.takePrefix window.length within
  have clippedReads (j : Fin window.length) : w.get (clipped.junction j) = (window.get j).junction := by
    rw [show clipped.junction j = floor.junction (j.castLE within) from rfl, floorReads]
    congr 1
    have valid : j.val < (floorRays.take window.length).length := prefixEq.symm ▸ j.isLt
    have agree : window[j.val] = (floorRays.take window.length)[j.val] := by
      apply List.getElem_of_eq
      exact prefixEq.symm
    exact List.getElem_take.symm.trans agree.symm
  have terminalUnder (p : Fin (ending.length+1)) :
      InsideTunnel (wallInterval layout.wallRank (terminal.gap p))
        (wallInterval layout.wallRank east.castSucc) :=
    ⟨(roofAll (terminalRoute.host p)).1.trans (terminalRoute.contains p).1,
      (terminalRoute.contains p).2.trans (roofAll (terminalRoute.host p)).2⟩
  have outsideEntry : ¬ InsideTunnel (wallInterval layout.wallRank entry.castSucc)
      (wallInterval layout.wallRank east.castSucc) := by
    intro held
    have ordered := layout.ordered entry.castSucc
    cases h : (w.get entry).switchWalls <;>
      simp only [h,wallInterval,InsideTunnel] at held outside <;>
      rcases outside with below | above <;> omega
  have finalGap : clipped.gap (Fin.last window.length) = exit.castSucc := Fin.ext exitAt.symm
  have terminalGap : terminal.gap 0 = finalEast.succ := Fin.ext (by change terminal.start+0 = finalEast.val+1; exact terminalStart)
  have endsInside : terminal.ContainsGap layout 0 (clipped.gap (Fin.last window.length)) := by
    simpa only [ContainsGap,finalGap,terminalGap] using exitInside
  have phaseEnds : tunnelPhase first w.get (outer.gap (Fin.last right.length)) =
      tunnelPhase first w.get (clipped.gap (Fin.last window.length)) := by
    have clipRays (j : Fin window.length) : (w.get (clipped.junction j)).switchWalls = true :=
      bRays (j.castLE within)
    have parity : right.length%2 = window.length%2 := by omega
    have startPhase : tunnelPhase first w.get (clipped.gap 0) = tunnelPhase first w.get (floor.gap 0) := rfl
    rw [RayProjection.phase_along_ray_run outer aRays, RayProjection.phase_along_ray_run clipped clipRays,
      startPhase,phase]
    simp only [Fin.val_last,parity]
  have sign : balance window = balance right := (congrArg balance prefixEq).symm.trans prefixBalance
  obtain ⟨covered,rest,copied,remaining,cut,windowSplit,rightSplit,terminalFit,copyFit,restFit⟩ :=
    window_matches_of_projected_terminal terminalRoute route outerReads terminalReads clippedReads
      marked markedEnding terminalBegins atStart atFinish finalKind outerEnd terminalStart
      (by change floor.start+window.length < finalEast.val; omega)
      starts exitAt exitPage endsInside phaseEnds terminalUnder outsideEntry exitWalls sign
  let beyond := floorRays.drop window.length
  have fullRead : floorRays = window ++ beyond := by
    rw [← prefixEq]
    exact (List.take_append_drop _ _).symm
  have remainingBalance : balance (right ++ beyond) = 0 := by
    rw [fullRead,balance_append,sign] at floorBalance
    simpa only [balance_append] using floorBalance
  exact ⟨covered,rest,beyond,copied,remaining,cut,fullRead.trans (congrArg (· ++ beyond) windowSplit),
    rightSplit,terminalFit,copyFit,restFit,remainingBalance⟩

end MapFolding.JunctionInterval
