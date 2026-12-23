import MapFolding.OpeningTailMatch

/-! Read the balance of a return occurring after the opening turn. -/

namespace MapFolding.GluingCandidate

open JunctionInterval TunnelWallOrder RayMatching RayProjection

/-- A return through the opening ray relates the balance of the earlier
floor to the balance of the portion of the opening run it has visited.
The sign of the correction is determined by the two exposed walls. -/
theorem opening_return_balance
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last : Ray}
    {layout : TunnelWallOrder first w.get}
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    {terminal : JunctionInterval w.length ending.length} {edge : Fin ending.length}
    (intervals : TerminalExteriorIntervals (word := w.get) suffix.entry terminal edge suffix.prefixRays)
    (terminalLater : pos.e.val < terminal.start)
    (entryRay : (w.get suffix.entry).switchWalls = true)
    (departureRay : (w.get (terminal.junction edge)).switchWalls = true)
    (aligned : TerminalDepartureAlignment layout suffix.entry (terminal.junction edge))
    (floorProjection : (reverseRayRun intervals.tailRays intervals.tail).RayProjection
      (reverseRayRun intervals.priorRays intervals.prior) layout.reverse)
    (start : floorProjection.host 0 = Fin.last intervals.tailRays.reverse.length)
    (short : ∀ p, floorProjection.host p ≠ 0)
    (j : Fin left.reverse.length)
    (openingProjection : (reverseRayRun intervals.tailRays intervals.tail).RayProjection
      ((reverseRayRun left pos.a).takePrefix j.val j.isLt.le) layout.reverse)
    (joinHost : floorProjection.host (Fin.last intervals.priorRays.reverse.length) = openingProjection.host 0)
    (finish : openingProjection.host (Fin.last j.val) = Fin.last intervals.tailRays.reverse.length)
    (exitPage : (terminal.junction edge).rev.val%2 = ((reverseRayRun left pos.a).junction j).val%2)
    (leaves : ¬ (reverseRayRun intervals.tailRays intervals.tail).ContainsGap layout.reverse
      (Fin.last intervals.tailRays.reverse.length) ((reverseRayRun left pos.a).junction j).succ) :
    let openingPrefix := left.reverse.take j.val
    let phase := tunnelPhase first w.get suffix.entry.castSucc
    let cut := (reverseRayRun left pos.a).junction j
    let side := decide ((layout.wallRank (false,suffix.entry.castSucc)).val <
      (layout.wallRank (false,cut.rev.succ)).val)
    balance intervals.priorRays - balance openingPrefix =
      (if phase ^^ side then 1 else -1) - (if phase then 1 else -1) := by
  let outer := reverseRayRun intervals.tailRays intervals.tail
  let opening := reverseRayRun left pos.a
  let depart := (terminal.junction edge).rev
  let cut := opening.junction j
  let reversedWord := fun i : Fin w.length => (w.get i.rev).reverseTurn
  let reversedFirst := tunnelPhase first w.get (Fin.last w.length)
  let size := intervals.priorRays.reverse.length+1+j.val
  have atLast : outer.ContainsGap layout.reverse (Fin.last intervals.tailRays.reverse.length) cut.castSucc :=
    finish ▸ openingProjection.contains (Fin.last j.val)
  have ⟨across,_⟩ := opening_ray_matches_departure_of_return pos suffix intervals
    terminalLater entryRay departureRay aligned j exitPage atLast leaves
  change InsideTunnel (wallInterval layout.reverse.wallRank cut.succ)
    (wallInterval layout.reverse.wallRank depart.succ) at across
  obtain ⟨whole,readStart,readEnd,wordRead,route,routeStart,ends,exposed,page,phase⟩ :=
    exposed_projection_through_opening pos suffix intervals terminalLater entryRay departureRay aligned
      floorProjection start short openingProjection joinHost
  obtain ⟨outerEnd,_,_,_,_⟩ := reversed_tail_boundary intervals.tail intervals.prior layout
    intervals.tailAt intervals.priorAt entryRay departureRay aligned.page aligned.inner aligned.innerPhase
  have port : outer.gap (Fin.last intervals.tailRays.reverse.length) = depart.castSucc := Fin.ext outerEnd
  have away : ∀ a, (layout.reverse.wallRank (a,cut.succ)).val <
        (wallInterval layout.reverse.wallRank (outer.gap (Fin.last intervals.tailRays.reverse.length))).1 ∨
      (wallInterval layout.reverse.wallRank (outer.gap (Fin.last intervals.tailRays.reverse.length))).2 <
        (layout.reverse.wallRank (a,cut.succ)).val := by
    have ray : (reversedWord depart).switchWalls = true := by
      simpa only [reversedWord,depart,Fin.rev_rev,Junction.switchWalls_reverseTurn] using departureRay
    have separated := ray_tunnels_disjoint layout.reverse ray
    have ordered := layout.reverse.ordered cut.succ
    rw [port]
    intro a
    cases a <;> simp only [InsideTunnel,BelowTunnel,wallInterval] at across separated ⊢ <;>
      rcases separated with lo | hi <;> omega
  have rays (i : Fin intervals.tailRays.reverse.length) : (reversedWord (outer.junction i)).switchWalls = true := by
    have read : reversedWord (outer.junction i) = (intervals.tailRays.reverse.get i).junction :=
      reverseRayRun_read intervals.tailRays intervals.tail intervals.tailReads i
    rw [read]
    cases intervals.tailRays.reverse.get i <;> rfl
  have exitAt : whole.start+size = cut.val := readEnd
  have exitSide : (outer.start+intervals.tailRays.reverse.length)%2 = cut.val%2 :=
    congrArg (·%2) outerEnd |>.trans exitPage
  have odd : size%2 = 1 := by
    change whole.start%2 = (outer.start+intervals.tailRays.reverse.length+1)%2 at page
    omega
  have adjusted := adjusted_balance_of_backward_projection_returning_at_exit outer whole layout.reverse rays odd
    page phase route routeStart (ends.trans finish) exposed exitAt exitSide away
  have openingEnd : whole.gap (Fin.last size) = cut.castSucc := Fin.ext exitAt
  have firstGap : whole.gap 0 = suffix.entry.rev.succ := Fin.ext (by simpa [JunctionInterval.gap] using readStart)
  have outsidePhase : tunnelPhase reversedFirst reversedWord (whole.gap 0) =
      tunnelPhase first w.get suffix.entry.castSucc := by
    dsimp only [reversedFirst,reversedWord]
    rw [phase_reverse,firstGap,Fin.rev_succ,Fin.rev_rev]
  have foldedWeight := adjustedPrefixWeight_single_west whole reversedWord
    (tunnelPhase reversedFirst reversedWord (whole.gap 0)) _ _ wordRead
  have noSwitch := final_phase_of_odd_single_west whole reversedWord _ _ wordRead odd
  change adjustedPrefixWeight whole reversedWord (tunnelPhase reversedFirst reversedWord (whole.gap 0)) size =
    (if tunnelPhase reversedFirst reversedWord (whole.gap 0) ^^
      decide ((layout.wallRank (false,(whole.gap 0).rev)).val <
        (layout.wallRank (tunnelPhase false (whole.letters reversedWord) (Fin.last size),
          (whole.gap (Fin.last size)).rev)).val) then 1 else -1) at adjusted
  rw [foldedWeight,noSwitch,outsidePhase,firstGap,openingEnd,Fin.rev_castSucc,
    balance_reverse] at adjusted
  simp only [Fin.rev_succ,Fin.rev_rev] at adjusted
  change balance intervals.priorRays - balance (left.reverse.take j.val) =
    (if tunnelPhase first w.get suffix.entry.castSucc ^^
      decide ((layout.wallRank (false,suffix.entry.castSucc)).val < (layout.wallRank (false,cut.rev.succ)).val)
      then 1 else -1) - (if tunnelPhase first w.get suffix.entry.castSucc then 1 else -1)
  omega

end MapFolding.GluingCandidate
