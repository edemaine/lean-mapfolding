import MapFolding.TerminalProjectionComposition
import MapFolding.ValleyStackTrace

/-! Read ordered ray matches from two projections and split them at the end of the terminal run. -/

namespace MapFolding.RayMatching

/-- Split a match at a given bottom boundary, recording the signed
balance that passes through the boundary. -/
theorem Arrangable.split_bottom {left right : Int} {top bottom : List Ray}
    (fit : Arrangable left right top bottom) (covered rest : List Ray)
    (split : bottom = covered ++ rest) :
    ∃ copied remaining cut, top = copied ++ remaining ∧
      Arrangable left cut copied covered ∧ Arrangable (-cut) right remaining rest := by
  induction fit generalizing covered rest with
  | @done left right bottom balanced =>
    refine ⟨[],[],balance covered-left,rfl,.done (by omega),.done ?_⟩
    rw [split,balance_append] at balanced
    omega
  | @matchRay left right ray top gap after lead fit ih =>
    rcases List.append_eq_append_iff.mp split with ⟨extra,earlier,tail⟩ | ⟨extra,later,tail⟩
    · cases extra with
      | nil =>
        simp only [List.append_nil,List.nil_append] at earlier tail
        subst covered
        subst rest
        exact ⟨[],ray :: top,0,rfl,.done (by simpa using lead),.matchRay (gap := []) rfl fit⟩
      | cons next restGap =>
        obtain ⟨same,tailEq⟩ := List.cons.inj tail
        subst next
        obtain ⟨copied,remaining,cut,read,fitLeft,fitRight⟩ := ih restGap rest tailEq
        refine ⟨ray :: copied,remaining,cut,by simp [read],?_,fitRight⟩
        rw [earlier]
        exact .matchRay lead fitLeft
    · refine ⟨[],ray :: top,balance covered-left,rfl,.done (by simp),?_⟩
      rw [tail]
      apply Arrangable.matchRay _ fit
      rw [later,balance_append] at lead
      omega

/-- Turn the compatible floor matches into the three pieces of a floor window. -/
theorem arrangable_of_matched_floor_window {ending reversedDescent reversedFloor : List Ray}
    (endMatch : Fin ending.length ↪o Fin reversedFloor.length)
    (descentMatch : Fin reversedDescent.length ↪o Fin reversedFloor.length)
    (endLabels : ∀ i, ending.get i = reversedFloor.get (endMatch i))
    (descentLabels : ∀ i, reversedDescent.get i = reversedFloor.get (descentMatch i))
    (endLevels : ∀ i, balance (ending.take i.val) = balance (reversedFloor.take (endMatch i).val))
    (descentLevels : ∀ i, balance (reversedDescent.take i.val) = balance (reversedFloor.take (descentMatch i).val))
    (marked : 0 < ending.length) (full : balance reversedFloor = balance reversedDescent)
    (selected : ∀ i, (descentMatch i).val ≤ (endMatch ⟨ending.length-1,by omega⟩).val →
      ∃ j, endMatch j = descentMatch i) :
    ∃ covered rest copied remaining cut,
      reversedFloor = covered ++ rest ∧ reversedDescent = copied ++ remaining ∧
      Arrangable 0 0 ending covered ∧ Arrangable 0 cut copied ending ∧ Arrangable (-cut) 0 remaining rest := by
  obtain ⟨covered,rest,read,terminal,compressed⟩ :=
    arrangable_of_compressed_prefix endMatch descentMatch endLabels descentLabels endLevels descentLevels marked full selected
  obtain ⟨copied,remaining,cut,original,leading,trailing⟩ := compressed.split_bottom ending rest rfl
  exact ⟨covered,rest,copied,remaining,cut,read,original,terminal,leading,trailing⟩

end MapFolding.RayMatching

namespace MapFolding.JunctionInterval

open RayProjection RayMatching

set_option maxRecDepth 130 in
set_option maxHeartbeats 60000 in
/-- A complete terminal projection and a floor projection through the
same hosts give the match for a descent within the floor window. -/
theorem window_matches_of_composed_routes
    {n : Nat} {first : Bool} {word : Fin n → Junction} {hostRays terminalRays floorRays : List Ray}
    {host : JunctionInterval n hostRays.length} {terminal : JunctionInterval n terminalRays.length}
    {floor : JunctionInterval n floorRays.length} {layout : TunnelWallOrder first word}
    (up : host.RayProjection terminal layout) (high : host.RayProjection floor layout)
    {k : Nat} {within : k ≤ floorRays.length}
    (low : terminal.RayProjection (floor.takePrefix k within) layout)
    (hostReads : ∀ j, word (host.junction j) = (hostRays.get j).junction)
    (terminalReads : ∀ j, word (terminal.junction j) = (terminalRays.get j).junction)
    (floorReads : ∀ j, word (floor.junction j) = (floorRays.get j).junction)
    (startHigh : high.host 0 = 0) (endHigh : high.host (Fin.last floorRays.length) = Fin.last hostRays.length)
    (startLow : low.host 0 = Fin.last terminalRays.length) (endLow : low.host (Fin.last k) = 0)
    (agrees : up.host (Fin.last terminalRays.length) = 0)
    (sideHigh : host.start % 2 = floor.start % 2)
    (phaseHigh : tunnelPhase first word (host.gap 0) = tunnelPhase first word (floor.gap 0))
    (sideLow : floor.start % 2 = (terminal.start+terminalRays.length+1) % 2)
    (phaseLow : tunnelPhase first word (floor.gap 0) =
      tunnelPhase first word (terminal.gap (Fin.last terminalRays.length)))
    (exposedHigh : high.StartWallExposedAt 0) (exposedLow : low.StartWallExposedAt (Fin.last terminalRays.length))
    (marked : 0 < terminalRays.length) (fullBalance : balance floorRays = balance hostRays) :
    ∃ covered rest copied remaining cut,
      floorRays = covered ++ rest ∧ hostRays = copied ++ remaining ∧
      Arrangable 0 0 terminalRays.reverse covered ∧ Arrangable 0 cut copied terminalRays.reverse ∧
        Arrangable (-cut) 0 remaining rest := by
  let full : host.RayProjection (floor.takePrefix floorRays.length le_rfl) layout := high
  have hf : full.host (Fin.last floorRays.length) = Fin.last hostRays.length := endHigh
  obtain ⟨outer,outerPos,outerRead,outerBalance⟩ := forward_projection_match host floor layout
    hostReads floorReads sideHigh phaseHigh full startHigh hf exposedHigh
  obtain ⟨inner,innerPos,innerRead,innerBalance⟩ := low.backward_prefix_match
    terminalReads floorReads sideLow phaseLow startLow endLow exposedLow
  have terminalNonempty : 0 < terminalRays.reverse.length := by simpa only [List.length_reverse] using marked
  let iEnd : Fin terminalRays.reverse.length := ⟨terminalRays.reverse.length-1, by omega⟩
  have switches (j : Fin hostRays.length) : (word (host.junction j)).switchWalls = true := by
    rw [hostReads j]
    cases hostRays.get j <;> rfl
  have endFits : (inner iEnd).val < k := by
    have cut := congrArg Fin.val (innerPos iEnd)
    exact cut.trans_lt (low.firstCrossing startLow endLow (iEnd.cast List.length_reverse).rev).cut.isLt
  have selected (i : Fin hostRays.length) (covered : outer i ≤ inner iEnd) :
      ∃ j, inner j = outer i := by
    have atOuter : outer i = (high.forwardCrossing startHigh endHigh i).cut := outerPos i
    let h := high.forwardCrossing startHigh endHigh i
    have through : h.cut ≤ inner iEnd := atOuter ▸ covered
    obtain ⟨j,atCut⟩ := composed_crossing_selected up high low startLow endLow switches
      (agrees.trans startHigh.symm) h endFits through
    let index : Fin terminalRays.reverse.length := j.rev.cast List.length_reverse.symm
    have indexRead : (index.cast List.length_reverse).rev = j := by
      change ((j.rev.cast List.length_reverse.symm).cast List.length_reverse).rev = j
      rw [Fin.cast_cast,Fin.cast_eq_self,Fin.rev_rev]
    have castRead := congrArg (fun p => (low.firstCrossing startLow endLow p).cut.castLE within) indexRead
    exact ⟨index,(innerPos index).trans (castRead.trans (atCut.trans atOuter.symm))⟩
  exact arrangable_of_matched_floor_window inner outer innerRead outerRead innerBalance outerBalance
    terminalNonempty fullBalance selected

end MapFolding.JunctionInterval
