import MapFolding.OpeningTailMatch
import MapFolding.OpeningReturnShortcut

/-! Read the balance of a return occurring after the opening turn. -/

namespace MapFolding.GluingCandidate

open JunctionInterval TunnelWallOrder RayMatching RayProjection

/-- A return through the opening ray relates the balance of the earlier
floor to the balance of the portion of the opening run it has visited.
The two end tunnels are nested, and their order determines the balance. -/
theorem opening_return_geometry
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
      (if phase ^^ side then 1 else -1) - (if phase then 1 else -1) ∧
    (InsideTunnel (wallInterval layout.wallRank suffix.entry.castSucc)
        (wallInterval layout.wallRank cut.rev.succ) ∨
      InsideTunnel (wallInterval layout.wallRank cut.rev.succ)
        (wallInterval layout.wallRank suffix.entry.castSucc)) ∧
    (balance intervals.priorRays = balance openingPrefix ↔
      InsideTunnel (wallInterval layout.wallRank suffix.entry.castSucc)
        (wallInterval layout.wallRank cut.rev.succ)) ∧
    tunnelPhase first w.get suffix.entry.succ = tunnelPhase first w.get cut.rev.castSucc ∧
    (balance intervals.priorRays = balance openingPrefix ↔
      InsideTunnel (wallInterval layout.wallRank suffix.entry.succ)
        (wallInterval layout.wallRank cut.rev.castSucc)) ∧
    (balance intervals.priorRays ≠ balance openingPrefix →
      InsideTunnel (wallInterval layout.wallRank cut.rev.castSucc)
        (wallInterval layout.wallRank suffix.entry.succ)) := by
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
  obtain ⟨outerEnd,priorBeg,reversePage,entryInside,_⟩ := reversed_tail_boundary intervals.tail intervals.prior layout
    intervals.tailAt intervals.priorAt entryRay departureRay aligned.page aligned.inner aligned.innerPhase
  have port : outer.gap (Fin.last intervals.tailRays.reverse.length) = depart.castSucc := Fin.ext outerEnd
  have ray : (reversedWord depart).switchWalls = true := by
    simpa only [reversedWord,depart,Fin.rev_rev,Junction.switchWalls_reverseTurn] using departureRay
  have wallOutside {g : Fin (w.length+1)}
      (inside : InsideTunnel (wallInterval layout.reverse.wallRank g)
        (wallInterval layout.reverse.wallRank depart.succ)) (a : Bool) :
      (layout.reverse.wallRank (a,g)).val <
        (wallInterval layout.reverse.wallRank (outer.gap (Fin.last intervals.tailRays.reverse.length))).1 ∨
      (wallInterval layout.reverse.wallRank (outer.gap (Fin.last intervals.tailRays.reverse.length))).2 <
        (layout.reverse.wallRank (a,g)).val := by
    have separated := ray_tunnels_disjoint layout.reverse ray
    have ordered := layout.reverse.ordered g
    rw [port]
    cases a <;> simp only [InsideTunnel,BelowTunnel,wallInterval] at inside separated ⊢ <;>
      rcases separated with lo | hi <;> omega
  have away := wallOutside across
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
  have oddTurns : Odd (Finset.univ.filter fun i : Fin size =>
      !(reversedWord (whole.junction i)).switchWalls).card := by
    have onlyRays (rs : List Ray) : (valleyLabels rs).countP (fun x => !x.switchWalls) = 0 := by
      apply List.countP_eq_zero.mpr
      intro x mem
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp mem
      cases r <;> decide
    change Odd (Finset.univ.filter fun i : Fin size => !((whole.letters reversedWord) i).switchWalls).card
    rw [← List.countP_ofFn (whole.letters reversedWord) (fun x => !x.switchWalls),wordRead]
    simp only [List.countP_append,onlyRays]
    decide
  have beginAt : whole.start = suffix.entry.rev.val+1 := readStart
  have samePage : (outer.start+intervals.tailRays.reverse.length)%2 = suffix.entry.rev.val%2 :=
    (congrArg (·%2) outerEnd).trans reversePage
  have nested := route.nested_return_ends_of_odd_turns rays beginAt exitAt samePage exitSide
    routeStart (ends.trans finish) oddTurns (wallOutside entryInside) away
  change InsideTunnel (wallInterval layout.wallRank (whole.gap 0).rev)
        (wallInterval layout.wallRank (whole.gap (Fin.last size)).rev) ∨
      InsideTunnel (wallInterval layout.wallRank (whole.gap (Fin.last size)).rev)
        (wallInterval layout.wallRank (whole.gap 0).rev) at nested
  rw [firstGap,openingEnd,Fin.rev_castSucc,Fin.rev_succ,Fin.rev_rev] at nested
  have startsAndEnds : tunnelPhase reversedFirst reversedWord (whole.gap (Fin.last size)) =
      tunnelPhase reversedFirst reversedWord (whole.gap 0) := by
    rw [← whole.phase_at,phase_xor_false,noSwitch,Bool.xor_false]
  have acrossPhase : tunnelPhase first w.get cut.rev.succ =
      tunnelPhase first w.get suffix.entry.castSucc := by
    change tunnelPhase (tunnelPhase first w.get (Fin.last w.length)) reversedWord (whole.gap (Fin.last size)) =
      tunnelPhase (tunnelPhase first w.get (Fin.last w.length)) reversedWord (whole.gap 0) at startsAndEnds
    simpa only [reversedWord,phase_reverse,firstGap,openingEnd,Fin.rev_castSucc,Fin.rev_succ,Fin.rev_rev]
      using startsAndEnds
  have exitRay : (w.get cut.rev).switchWalls = true := by
    have read := reverseRayRun_read left pos.a pos.readA j
    have ray : (reversedWord cut).switchWalls = true := by
      change ((w.get (opening.junction j).rev).reverseTurn).switchWalls = true
      rw [show opening = reverseRayRun left pos.a from rfl,read]
      cases left.reverse.get j <;> rfl
    simpa only [reversedWord,Junction.switchWalls_reverseTurn] using ray
  have endPhase : tunnelPhase first w.get suffix.entry.succ = tunnelPhase first w.get cut.rev.castSucc := by
    rw [tunnelPhase_succ,entryRay,Bool.xor_true,← acrossPhase,tunnelPhase_succ,exitRay,Bool.xor_true,Bool.not_not]
  have balancedIff :
      balance intervals.priorRays = balance (left.reverse.take j.val) ↔
        InsideTunnel (wallInterval layout.wallRank suffix.entry.castSucc)
          (wallInterval layout.wallRank cut.rev.succ) := by
    constructor
    · intro equal
      rcases nested with west | east
      · exact west
      · have climbs : (layout.wallRank (false,suffix.entry.castSucc)).val <
            (layout.wallRank (false,cut.rev.succ)).val := east.1
        rw [equal,decide_eq_true climbs,Bool.xor_true] at adjusted
        cases h : tunnelPhase first w.get suffix.entry.castSucc <;> simp [h] at adjusted
    · intro west
      have falls : ¬ (layout.wallRank (false,suffix.entry.castSucc)).val <
          (layout.wallRank (false,cut.rev.succ)).val := not_lt_of_gt west.1
      rw [decide_eq_false falls,Bool.xor_false] at adjusted
      omega
  refine ⟨?_,nested,balancedIff,endPhase,?_⟩
  · change balance intervals.priorRays - balance (left.reverse.take j.val) =
      (if tunnelPhase first w.get suffix.entry.castSucc ^^
        decide ((layout.wallRank (false,suffix.entry.castSucc)).val < (layout.wallRank (false,cut.rev.succ)).val)
        then 1 else -1) - (if tunnelPhase first w.get suffix.entry.castSucc then 1 else -1)
    omega
  · have outerEnter : InsideTunnel (wallInterval layout.reverse.wallRank suffix.entry.rev.succ)
        (wallInterval layout.reverse.wallRank depart.castSucc) := by
      change InsideTunnel (wallInterval layout.wallRank suffix.entry.rev.succ.rev)
        (wallInterval layout.wallRank depart.castSucc.rev)
      simpa only [depart,Fin.rev_succ,Fin.rev_castSucc,Fin.rev_rev] using aligned.outer
    have outerExit : InsideTunnel (wallInterval layout.reverse.wallRank cut.castSucc)
        (wallInterval layout.reverse.wallRank depart.castSucc) := by
      simpa only [ContainsGap,port] using atLast
    have order : suffix.entry.rev < cut := by
      change suffix.entry.rev.val < cut.val
      omega
    have reversedEntry : (reversedWord suffix.entry.rev).switchWalls = true := by
      simpa only [reversedWord,Fin.rev_rev,Junction.switchWalls_reverseTurn] using entryRay
    have reversedExit : (reversedWord cut).switchWalls = true := by
      simpa only [reversedWord,Junction.switchWalls_reverseTurn] using exitRay
    have tracks := nesting_across_return_rays layout.reverse order (reversePage.symm.trans exitPage)
      ray reversedEntry reversedExit entryInside outerEnter outerExit across
    change
      (InsideTunnel (wallInterval layout.wallRank suffix.entry.rev.succ.rev) (wallInterval layout.wallRank cut.castSucc.rev) ↔
        InsideTunnel (wallInterval layout.wallRank suffix.entry.rev.castSucc.rev) (wallInterval layout.wallRank cut.succ.rev)) ∧
      (InsideTunnel (wallInterval layout.wallRank cut.castSucc.rev) (wallInterval layout.wallRank suffix.entry.rev.succ.rev) ↔
        InsideTunnel (wallInterval layout.wallRank cut.succ.rev) (wallInterval layout.wallRank suffix.entry.rev.castSucc.rev))
      at tracks
    simp only [Fin.rev_succ,Fin.rev_castSucc,Fin.rev_rev] at tracks
    refine ⟨balancedIff.trans tracks.1,fun unequal => tracks.2.mp ?_⟩
    exact nested.resolve_left (fun west => unequal (balancedIff.mpr west))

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
  exact (opening_return_geometry pos suffix intervals terminalLater entryRay departureRay aligned
    floorProjection start short j openingProjection joinHost finish exitPage leaves).1

end MapFolding.GluingCandidate
