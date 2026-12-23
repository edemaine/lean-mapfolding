import MapFolding.TerminalWindowMatching

/-! Read the floor window from its exterior end and return its matches in the original traversal. -/

namespace MapFolding.JunctionInterval

open RayMatching RayProjection TunnelWallOrder

/-- Transport a ray projection through intervals with the same endpoints. -/
def RayProjection.reindex
    {n a b a' b' : Nat} {first : Bool} {word : Fin n → Junction}
    {outer : JunctionInterval n a} {middle : JunctionInterval n b}
    {outer' : JunctionInterval n a'} {middle' : JunctionInterval n b'}
    {layout : TunnelWallOrder first word} (route : outer.RayProjection middle layout)
    (outerSize : a = a') (middleSize : b = b')
    (outerStart : outer.start = outer'.start) (middleStart : middle.start = middle'.start) :
    outer'.RayProjection middle' layout := by
  subst a'
  subst b'
  have eqOuter : outer = outer' := by cases outer; cases outer'; simp_all
  have eqMiddle : middle = middle' := by cases middle; cases middle'; simp_all
  subst outer'
  subst middle'
  exact route

@[simp] theorem RayProjection.reindex_host_val
    {n a b a' b' : Nat} {first : Bool} {word : Fin n → Junction}
    {outer : JunctionInterval n a} {middle : JunctionInterval n b}
    {outer' : JunctionInterval n a'} {middle' : JunctionInterval n b'}
    {layout : TunnelWallOrder first word} (route : outer.RayProjection middle layout)
    (outerSize : a = a') (middleSize : b = b')
    (outerStart : outer.start = outer'.start) (middleStart : middle.start = middle'.start)
    (p : Fin (b'+1)) :
    ((route.reindex outerSize middleSize outerStart middleStart).host p).val =
      (route.host (p.cast (congrArg (·+1) middleSize.symm))).val := by
  subst a'
  subst b'
  have eqOuter : outer = outer' := by cases outer; cases outer'; simp_all
  have eqMiddle : middle = middle' := by cases middle; cases middle'; simp_all
  subst outer'
  subst middle'
  rfl

/-- Read both matches from the reversed floor when the terminal and floor
projections use the same descent, between the two exterior floor cuts. -/
theorem window_matches_of_exterior_floor
    {n : Nat} {first : Bool} {word : Fin n → Junction} {aRays bRays cRays : List Ray}
    {host : JunctionInterval n aRays.length} {terminal : JunctionInterval n bRays.length}
    {floor : JunctionInterval n cRays.length} {layout : TunnelWallOrder first word}
    (up : host.RayProjection terminal layout) (high : host.RayProjection floor layout)
    (hostReads : ∀ j, word (host.junction j) = (aRays.get j).junction)
    (terminalReads : ∀ j, word (terminal.junction j) = (bRays.get j).junction)
    (floorReads : ∀ j, word (floor.junction j) = (cRays.get j).junction)
    (hostMarked : 0 < aRays.length) (terminalMarked : 0 < bRays.length)
    (upEnd : up.host (Fin.last bRays.length) = 0)
    (highStart : high.host 0 = 0) (highEnd : high.host (Fin.last cRays.length) = Fin.last aRays.length)
    {west entry edge : Fin n} (westKind : word west = .west)
    (atWest : terminal.start+bRays.length = west.val)
    (atEntry : floor.start = entry.val+1) (atEdge : floor.start+cRays.length = edge.val)
    (entryPage : entry.val % 2 = west.val % 2) (westBeforeFloor : west.val < floor.start)
    (incidentPage : (host.junction ⟨0,hostMarked⟩).val % 2 ≠ west.val % 2)
    (firstHost : host.gap 0 = west.succ)
    (startInside : terminal.ContainsGap layout (Fin.last bRays.length) (floor.gap 0))
    (hostSide : host.start % 2 = floor.start % 2)
    (hostPhase : tunnelPhase first word (host.gap 0) = tunnelPhase first word (floor.gap 0))
    {roof : Fin (n+1)}
    (terminalUnder : ∀ p, InsideTunnel (wallInterval layout.wallRank (terminal.gap p))
      (wallInterval layout.wallRank roof))
    (exitOutside : ¬ InsideTunnel (wallInterval layout.wallRank edge.succ)
      (wallInterval layout.wallRank roof))
    (entryWall : (layout.wallRank ((word entry).switchWalls,entry.castSucc)).val <
        (wallInterval layout.wallRank (host.gap 0)).1 ∨
      (wallInterval layout.wallRank (host.gap 0)).2 <
        (layout.wallRank ((word entry).switchWalls,entry.castSucc)).val)
    (balance : balance cRays = balance aRays) :
    ∃ covered rest copied remaining cut,
      cRays = covered ++ rest ∧ aRays = copied ++ remaining ∧
      Arrangable 0 0 bRays.reverse covered ∧ Arrangable 0 cut copied bRays.reverse ∧
        Arrangable (-cut) 0 remaining rest := by
  have aSwitch (j : Fin aRays.length) : (word (host.junction j)).switchWalls = true := by
    rw [hostReads]
    cases aRays.get j <;> rfl
  have bSwitch (j : Fin bRays.length) : (word (terminal.junction j)).switchWalls = true := by
    rw [terminalReads]
    cases bRays.get j <;> rfl
  have cSwitch (j : Fin cRays.length) : (word (floor.junction j)).switchWalls = true := by
    rw [floorReads]
    cases cRays.get j <;> rfl
  obtain ⟨k,within,low,lowStart,lowEnd⟩ := exists_nested_backward_projection_at_exterior
    up high hostMarked terminalMarked aSwitch bSwitch cSwitch upEnd highStart highEnd
    westKind atWest westBeforeFloor incidentPage firstHost startInside terminalUnder exitOutside atEdge
  have phaseLow : tunnelPhase first word (floor.gap 0) =
      tunnelPhase first word (terminal.gap (Fin.last bRays.length)) := by
    have turn : (word west).switchWalls = false := by rw [westKind]; rfl
    have port : terminal.gap (Fin.last bRays.length) = west.castSucc := Fin.ext atWest
    rw [← hostPhase,firstHost,port,tunnelPhase_succ,turn,Bool.xor_false]
  have higher : high.StartWallExposedAt 0 := by
    intro j odd before after a
    apply start_wall_clear_of_external_entry floor layout atEntry (host.gap 0) j odd _ _ entryWall a
    · exact before ▸ high.contains j.castSucc
    · exact after ▸ high.contains j.succ
  have insidePort := up.contains (Fin.last bRays.length)
  rw [ContainsGap,upEnd] at insidePort
  have lowerEntryWall : (layout.wallRank ((word entry).switchWalls,entry.castSucc)).val <
        (wallInterval layout.wallRank (terminal.gap (Fin.last bRays.length))).1 ∨
      (wallInterval layout.wallRank (terminal.gap (Fin.last bRays.length))).2 <
        (layout.wallRank ((word entry).switchWalls,entry.castSucc)).val := by
    rcases entryWall with below | above
    · exact Or.inl (below.trans insidePort.1)
    · exact Or.inr (insidePort.2.trans above)
  have lower : low.StartWallExposedAt (Fin.last bRays.length) := by
    intro j odd before after a
    apply start_wall_clear_of_external_entry (floor.takePrefix k within) layout atEntry
      (terminal.gap (Fin.last bRays.length)) j odd _ _ lowerEntryWall a
    · exact before ▸ low.contains j.castSucc
    · exact after ▸ low.contains j.succ
  exact window_matches_of_composed_routes up high low hostReads terminalReads floorReads
    highStart highEnd lowStart lowEnd upEnd hostSide hostPhase (by omega) phaseLow higher lower
    terminalMarked balance

/-- Translate the backward-floor window into the original ray lists. -/
theorem window_matches_of_projected_terminal
    {n : Nat} {first : Bool} {word : Fin n → Junction} {aRays bRays cRays : List Ray}
    {host : JunctionInterval n aRays.length} {terminal : JunctionInterval n bRays.length}
    {floor : JunctionInterval n cRays.length} {layout : TunnelWallOrder first word}
    (terminalRoute : host.RayProjection terminal layout) (floorRoute : host.RayProjection floor layout)
    (hostReads : ∀ j, word (host.junction j) = (aRays.get j).junction)
    (terminalReads : ∀ j, word (terminal.junction j) = (bRays.get j).junction)
    (floorReads : ∀ j, word (floor.junction j) = (cRays.get j).junction)
    (hostMarked : 0 < aRays.length) (terminalMarked : 0 < bRays.length)
    (terminalStart : terminalRoute.host 0 = Fin.last aRays.length)
    (floorStart : floorRoute.host 0 = 0) (floorEnd : floorRoute.host (Fin.last cRays.length) = Fin.last aRays.length)
    {east entry exit : Fin n} (eastKind : word east = .east)
    (hostEndAt : host.start+aRays.length = east.val)
    (terminalStartAt : terminal.start = east.val+1) (floorBeforeEast : floor.start+cRays.length < east.val)
    (entryAt : floor.start = entry.val+1) (exitAt : exit.val = floor.start+cRays.length)
    (exitPage : exit.val % 2 = east.val % 2)
    (endInside : terminal.ContainsGap layout 0 (floor.gap (Fin.last cRays.length)))
    (phase : tunnelPhase first word (host.gap (Fin.last aRays.length)) =
      tunnelPhase first word (floor.gap (Fin.last cRays.length)))
    {roof : Fin (n+1)}
    (terminalUnder : ∀ p, InsideTunnel (wallInterval layout.wallRank (terminal.gap p))
      (wallInterval layout.wallRank roof))
    (entryOutside : ¬ InsideTunnel (wallInterval layout.wallRank entry.castSucc)
      (wallInterval layout.wallRank roof))
    (exitWalls : ∀ a, (layout.wallRank (a,exit.succ)).val <
        (wallInterval layout.wallRank (host.gap (Fin.last aRays.length))).1 ∨
      (wallInterval layout.wallRank (host.gap (Fin.last aRays.length))).2 <
        (layout.wallRank (a,exit.succ)).val)
    (balanceTotal : balance cRays = balance aRays) :
    ∃ covered rest copied remaining cut,
      cRays = (covered ++ rest).reverse ∧ aRays = (copied ++ remaining).reverse ∧
      Arrangable 0 0 bRays covered ∧ Arrangable 0 cut copied bRays ∧
        Arrangable (-cut) 0 remaining rest := by
  let h := reverseRayRun aRays host
  let t := reverseRayRun bRays terminal
  let f := reverseRayRun cRays floor
  let up : h.RayProjection t layout.reverse :=
    terminalRoute.reverse_traversal.reindex List.length_reverse.symm List.length_reverse.symm rfl rfl
  let high : h.RayProjection f layout.reverse :=
    floorRoute.reverse_traversal.reindex List.length_reverse.symm List.length_reverse.symm rfl rfl
  have upEnd : up.host (Fin.last bRays.reverse.length) = 0 := by
    apply Fin.ext
    refine (RayProjection.reindex_host_val (outer' := h) (middle' := t) terminalRoute.reverse_traversal
      List.length_reverse.symm List.length_reverse.symm rfl rfl (Fin.last _)).trans ?_
    have index : ((Fin.last bRays.reverse.length).cast (congrArg (·+1) List.length_reverse)).rev = 0 :=
      Fin.ext (by simp)
    change (terminalRoute.host (((Fin.last bRays.reverse.length).cast _).rev)).rev.val = 0
    rw [index,terminalStart,Fin.rev_last]
    rfl
  have highStart : high.host 0 = 0 := by
    apply Fin.ext
    refine (RayProjection.reindex_host_val (outer' := h) (middle' := f) floorRoute.reverse_traversal
      List.length_reverse.symm List.length_reverse.symm rfl rfl 0).trans ?_
    have index : ((0 : Fin (cRays.reverse.length+1)).cast (congrArg (·+1) List.length_reverse)).rev =
        Fin.last cRays.length := Fin.ext (by simp)
    change (floorRoute.host (((0 : Fin (cRays.reverse.length+1)).cast _).rev)).rev.val = 0
    rw [index,floorEnd,Fin.rev_last]
    rfl
  have highEnd : high.host (Fin.last cRays.reverse.length) = Fin.last aRays.reverse.length := by
    apply Fin.ext
    refine (RayProjection.reindex_host_val (outer' := h) (middle' := f) floorRoute.reverse_traversal
      List.length_reverse.symm List.length_reverse.symm rfl rfl (Fin.last _)).trans ?_
    have index : ((Fin.last cRays.reverse.length).cast (congrArg (·+1) List.length_reverse)).rev = 0 :=
      Fin.ext (by simp)
    change (floorRoute.host (((Fin.last cRays.reverse.length).cast _).rev)).rev.val = aRays.reverse.length
    rw [index,floorStart,Fin.rev_zero,List.length_reverse]
    rfl
  have west : (word east.rev.rev).reverseTurn = .west := by rw [Fin.rev_rev,eastKind]; rfl
  have hStart : h.start = n-(host.start+aRays.length) := rfl
  have tStart : t.start = n-(terminal.start+bRays.length) := rfl
  have fStart : f.start = n-(floor.start+cRays.length) := rfl
  have hostFits := host.fits
  have terminalFits := terminal.fits
  have floorFits := floor.fits
  have eastBound := east.isLt
  have entryBound := entry.isLt
  have exitBound := exit.isLt
  have atWest : t.start+bRays.reverse.length = east.rev.val := by
    simp only [tStart,List.length_reverse,Fin.val_rev]
    omega
  have atEntry : f.start = exit.rev.val+1 := by simp only [fStart,Fin.val_rev]; omega
  have atEdge : f.start+cRays.reverse.length = entry.rev.val := by
    simp only [fStart,List.length_reverse,Fin.val_rev]
    omega
  have entryPage : exit.rev.val%2 = east.rev.val%2 := by simp only [Fin.val_rev]; omega
  have westBeforeFloor : east.rev.val < f.start := by simp only [fStart,Fin.val_rev]; omega
  have aPos : 0 < aRays.reverse.length := by simpa using hostMarked
  have bPos : 0 < bRays.reverse.length := by simpa using terminalMarked
  have incidentPage : (h.junction ⟨0,aPos⟩).val%2 ≠ east.rev.val%2 := by
    change (h.start+0)%2 ≠ east.rev.val%2
    simp only [hStart,hostEndAt,Fin.val_rev]
    omega
  have hZero : (h.gap 0).rev = host.gap (Fin.last aRays.length) := by
    simp only [h,reverseRayRun_gap,Fin.rev_rev]
    congr 1
  have fZero : (f.gap 0).rev = floor.gap (Fin.last cRays.length) := by
    simp only [f,reverseRayRun_gap,Fin.rev_rev]
    congr 1
  have tLast : (t.gap (Fin.last bRays.reverse.length)).rev = terminal.gap 0 := by
    simp only [t,reverseRayRun_gap,Fin.rev_rev]
    congr 1
    apply Fin.ext
    simp
  have firstHost : h.gap 0 = east.rev.succ := by
    apply Fin.rev_injective
    rw [hZero,Fin.rev_succ,Fin.rev_rev]
    exact Fin.ext hostEndAt
  have startInside : t.ContainsGap layout.reverse (Fin.last bRays.reverse.length) (f.gap 0) := by
    change InsideTunnel (wallInterval layout.wallRank (f.gap 0).rev)
      (wallInterval layout.wallRank (t.gap (Fin.last bRays.reverse.length)).rev)
    rwa [fZero,tLast]
  have hostSide : h.start%2 = f.start%2 := by
    simp only [hStart,fStart,hostEndAt,← exitAt]
    omega
  have hostPhase :
      tunnelPhase (tunnelPhase first word (Fin.last n)) (fun j => (word j.rev).reverseTurn) (h.gap 0) =
        tunnelPhase (tunnelPhase first word (Fin.last n)) (fun j => (word j.rev).reverseTurn) (f.gap 0) := by
    rwa [phase_reverse,phase_reverse,hZero,fZero]
  have terminalRoof (p : Fin (bRays.reverse.length+1)) :
      InsideTunnel (wallInterval layout.reverse.wallRank (t.gap p))
        (wallInterval layout.reverse.wallRank roof.rev) := by
    change InsideTunnel (wallInterval layout.wallRank (t.gap p).rev)
      (wallInterval layout.wallRank roof.rev.rev)
    rw [show t.gap p = _ from reverseRayRun_gap bRays terminal p,Fin.rev_rev,Fin.rev_rev]
    exact terminalUnder _
  have exterior : ¬ InsideTunnel (wallInterval layout.reverse.wallRank entry.rev.succ)
      (wallInterval layout.reverse.wallRank roof.rev) := by
    change ¬ InsideTunnel (wallInterval layout.wallRank entry.rev.succ.rev)
      (wallInterval layout.wallRank roof.rev.rev)
    simpa only [Fin.rev_succ,Fin.rev_rev] using entryOutside
  have entryWall (a : Bool) : (layout.reverse.wallRank (a,exit.rev.castSucc)).val <
        (wallInterval layout.reverse.wallRank (h.gap 0)).1 ∨
      (wallInterval layout.reverse.wallRank (h.gap 0)).2 <
        (layout.reverse.wallRank (a,exit.rev.castSucc)).val := by
    simpa only [TunnelWallOrder.reverse,wallInterval,Fin.rev_castSucc,Fin.rev_rev,hZero] using exitWalls a
  obtain ⟨covered,rest,copied,remaining,cut,splitFloor,splitHost,terminalFit,copyFit,restFit⟩ :=
    window_matches_of_exterior_floor up high (reverseRayRun_read aRays host hostReads)
      (reverseRayRun_read bRays terminal terminalReads) (reverseRayRun_read cRays floor floorReads)
      aPos bPos upEnd highStart highEnd west atWest atEntry atEdge entryPage westBeforeFloor incidentPage
      firstHost startInside hostSide hostPhase terminalRoof exterior (entryWall _)
      (by simpa only [balance_reverse] using balanceTotal)
  refine ⟨covered,rest,copied,remaining,cut,?_,?_,?_,?_,restFit⟩
  · simpa only [List.reverse_reverse] using congrArg List.reverse splitFloor
  · simpa only [List.reverse_reverse] using congrArg List.reverse splitHost
  · simpa only [List.reverse_reverse] using terminalFit
  · simpa only [List.reverse_reverse] using copyFit

end MapFolding.JunctionInterval
