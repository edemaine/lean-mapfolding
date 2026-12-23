import MapFolding.UnmarkedAscentExteriorCompleteness
import MapFolding.TerminalDepartureTransport

/-! Reproject a terminal departure after shortening its exterior floor. -/

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching TunnelWallOrder StackAssembly

/-- After shortening a floor return, the retained terminal departure
either gives a match or stops at an earlier entry into the ascent.
The other possibility is a match of the opening run with the shortened floor. -/
theorem earlier_exterior_stop_of_shortened_floor
    {w reduced : List Junction} {first shorterFirst : Bool}
    {left floor shortFloor before ending : List Ray} {last : Ray}
    {layout : TunnelWallOrder first w.get} (shorter : TunnelWallOrder shorterFirst reduced.get)
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    {terminal : JunctionInterval w.length ending.length} {finalEast : Fin w.length}
    (outerEnd : pos.d.start+(before ++ [last]).length = finalEast.val)
    (terminalStart : terminal.start = finalEast.val+1)
    (departure : TerminalDeparture pos.d terminal layout pos.v)
    {cut : Fin w.length}
    (cutInside : InsideTunnel (wallInterval layout.wallRank cut.castSucc)
      (wallInterval layout.wallRank (terminal.junction departure.edge).castSucc))
    (cutOrder : cut < suffix.entry)
    (markedOpening : left ≠ [])
    (floorLengths : shortFloor.length + (suffix.entry.val-cut.val) = floor.length)
    (read : reduced = valleyLabels left ++ [Junction.east] ++ valleyLabels shortFloor ++
      [Junction.west,Junction.east] ++ valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending)
    (col : Fin (reduced.length+1) → Fin (w.length+1))
    (location : ∀ p, (col p).val = if p.val ≤ cut.val then p.val else p.val + (suffix.entry.val-cut.val))
    (compares : ∀ a b, shorter.wallRank a < shorter.wallRank b ↔
      layout.wallRank (a.1,col a.2) < layout.wallRank (b.1,col b.2)) :
    (∃ net, Arrangable 0 net left.reverse shortFloor) ∨ MatchedTerminalDeparture reduced ∨
      ∃ next : UnmarkedAscentExteriorData reduced, next.left = left ∧ next.floor = shortFloor ∧
        next.suffix.entry.val < cut.val ∧
        ExteriorTerminalStops next.layout next.intervals := by
  obtain ⟨newPos⟩ := three_turn_ray_positions (w := reduced) (trailing := [Junction.east] ++ valleyLabels ending)
    left shortFloor [] (before ++ [last]) (by simpa [valleyLabels,List.append_assoc] using read)
  rcases newPos.unmarked_floor_suffix shorter (by simp) with opening | newSuffix
  · exact Or.inl opening
  obtain ⟨newSuffix⟩ := newSuffix
  let d := suffix.entry.val-cut.val
  have order : cut.val < suffix.entry.val := cutOrder
  have oldWest := pos.bEnd
  have newWest := newPos.bEnd
  have westShift : newPos.u.val+d = pos.u.val := by
    have oldBase := pos.bStart
    have newBase := newPos.bStart
    change shortFloor.length+d = floor.length at floorLengths
    omega
  have eastShift : newPos.v.val+d = pos.v.val := by
    have oldEnd := pos.cEnd
    have newEnd := newPos.cEnd
    simp only [List.length_nil,Nat.add_zero] at oldEnd newEnd
    have oldBeg := pos.cBeg
    have newBeg := newPos.cBeg
    omega
  have outerShift : newPos.d.start+d = pos.d.start := by
    have oldBeg := pos.dBeg
    have newBeg := newPos.dBeg
    omega
  have cutBeforeWest : cut.val < newPos.u.val := by
    have suffixEnd := suffix.finish
    have suffixAt := suffix.entryAt
    dsimp only [d] at westShift
    omega
  let descentPrefix := valleyLabels left ++ [Junction.east] ++ valleyLabels shortFloor ++
    [Junction.west,Junction.east] ++ valleyLabels (before ++ [last])
  have descentEnd : newPos.d.start+(before ++ [last]).length = descentPrefix.length := by
    have starts := newPos.dBeg
    have beginFloor := newPos.bStart
    have ascentStart := newPos.cBeg
    have ascentEnd := newPos.cEnd
    simp only [List.length_nil,Nat.add_zero] at ascentEnd
    simp only [descentPrefix,valleyLabels,List.length_append,List.length_map,List.length_cons,List.length_nil]
    omega
  obtain ⟨newEast,finalAt,finalKind⟩ := turn_at_append (w := reduced) (pre := descentPrefix)
    (turn := Junction.east) (post := valleyLabels ending) (by simpa [descentPrefix,List.append_assoc] using read)
  obtain ⟨newTerminal,terminalAt,terminalReads⟩ := ray_interval_of_append (w := reduced)
    (pre := descentPrefix ++ [Junction.east]) (rays := ending) (post := [])
    (by simpa [descentPrefix,List.append_assoc] using read)
  have newTerminalStart : newTerminal.start = newEast.val+1 := by simp [terminalAt,finalAt]
  have newOuterEnd := descentEnd.trans finalAt.symm
  have terminalShift : newTerminal.start+d = terminal.start := by omega
  have outerCols (i : Fin ((before ++ [last]).length+1)) :
      col (newPos.d.gap i) = pos.d.gap i := by
    apply Fin.ext
    rw [location,ite_eq_right]
    · change newPos.d.start+i.val+d = pos.d.start+i.val
      omega
    · change ¬ newPos.d.start+i.val ≤ cut.val
      have := newPos.dBeg
      have := newPos.cBeg
      have h := newPos.cEnd
      simp only [List.length_nil,Nat.add_zero] at h
      omega
  have terminalCols (i : Fin (ending.length+1)) :
      col (newTerminal.gap i) = terminal.gap i := by
    apply Fin.ext
    rw [location,ite_eq_right]
    · change newTerminal.start+i.val+d = terminal.start+i.val
      omega
    · change ¬ newTerminal.start+i.val ≤ cut.val
      have := newPos.dBeg
      have := newPos.cBeg
      have h := newPos.cEnd
      simp only [List.length_nil,Nat.add_zero] at h
      omega
  have eastCol : col newPos.v.castSucc = pos.v.castSucc := by
    apply Fin.ext
    rw [location,ite_eq_right]
    · exact eastShift
    · change ¬ newPos.v.val ≤ cut.val
      have := newPos.cBeg
      have h := newPos.cEnd
      simp only [List.length_nil,Nat.add_zero] at h
      omega
  let newDeparture := departure.restrict outerShift terminalShift eastShift outerCols terminalCols eastCol compares
  rcases matched_departure_or_stops_on_exterior_floor shorter newPos newSuffix newTerminal finalKind
      newOuterEnd newTerminalStart terminalReads newDeparture read with matched | ⟨intervals,stops⟩
  · exact Or.inr (Or.inl matched)
  refine Or.inr (Or.inr ⟨⟨left,shortFloor,before,ending,last,markedOpening,shorterFirst,shorter,newPos,newSuffix,
    newTerminal,newEast,finalKind,newOuterEnd,newTerminalStart,terminalReads,newDeparture,intervals,read⟩,rfl,rfl,?_,stops⟩)
  have departureInside : InsideTunnel (wallInterval layout.wallRank (terminal.junction departure.edge).castSucc)
      (wallInterval layout.wallRank pos.v.castSucc) := by
    have contained := departure.route.contains (Fin.last departure.edge.val)
    have depAt : (terminal.takePrefix departure.edge.val departure.edge.isLt.le).gap
        (Fin.last departure.edge.val) = (terminal.junction departure.edge).castSucc := Fin.ext rfl
    have rightAt : pos.d.gap 0 = pos.v.succ := Fin.ext pos.dBeg
    rw [ContainsGap,departure.finish,depAt,rightAt] at contained
    have step := layout.step pos.v
    rw [pos.vKind] at step
    exact ⟨step.1.trans contained.1,contained.2.trans step.2⟩
  change newSuffix.entry.val < cut.val
  by_contra! later
  have endNew := newSuffix.finish
  have atNew := newSuffix.entryAt
  have hi : newSuffix.entry.val ≤ newPos.u.val := by omega
  have retainedInside : InsideTunnel (wallInterval layout.wallRank (col newSuffix.entry.castSucc))
      (wallInterval layout.wallRank pos.v.castSucc) := by
    rcases Nat.eq_or_lt_of_le later with same | after
    · have seam : col newSuffix.entry.castSucc = cut.castSucc := Fin.ext (by
        rw [location]
        change (if newSuffix.entry.val ≤ cut.val then newSuffix.entry.val else newSuffix.entry.val+d) = cut.val
        rw [ite_eq_left same.ge,same])
      rw [seam]
      exact ⟨departureInside.1.trans cutInside.1,cutInside.2.trans departureInside.2⟩
    · let p : Fin (suffix.rays.length+1) := ⟨newSuffix.entry.val-cut.val-1, by
        have := suffix.finish
        have := suffix.entryAt
        dsimp only [d] at westShift
        omega⟩
      have atSuffix : col newSuffix.entry.castSucc = suffix.floor.gap p := Fin.ext (by
        rw [location,ite_eq_right (show ¬ newSuffix.entry.castSucc.val ≤ cut.val from after.not_ge)]
        change newSuffix.entry.val+d = suffix.floor.start+(newSuffix.entry.val-cut.val-1)
        have := suffix.entryAt
        dsimp only [d]
        omega)
      rw [atSuffix]
      exact suffix.inside p
  have newInside : InsideTunnel (wallInterval shorter.wallRank newSuffix.entry.castSucc)
      (wallInterval shorter.wallRank newPos.v.castSucc) :=
    (inside_iff_of_retained_walls compares _ _).mpr (eastCol.symm ▸ retainedInside)
  have exposed := newSuffix.outside
  cases side : (reduced.get newSuffix.entry).switchWalls <;>
    simp only [side,InsideTunnel,wallInterval] at exposed newInside <;>
    have ordered := shorter.ordered newSuffix.entry.castSucc <;>
    omega

end MapFolding.GluingCandidate
