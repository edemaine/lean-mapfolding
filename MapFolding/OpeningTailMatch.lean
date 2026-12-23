import MapFolding.AdjustedRayMatch
import MapFolding.OpeningTailProjection
import MapFolding.ProjectionJoin

/-! Read an adjusted terminal match when the projection reaches the far
host while following the opening rays. -/

namespace MapFolding.GluingCandidate

open JunctionInterval TunnelWallOrder RayMatching RayProjection

/-- Join the floor and opening projections, preserving the exposed
starting wall and the end host of the opening projection. -/
theorem exposed_projection_through_opening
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
    {count : Nat} {within : count ≤ left.reverse.length}
    (openingProjection : (reverseRayRun intervals.tailRays intervals.tail).RayProjection
      ((reverseRayRun left pos.a).takePrefix count within) layout.reverse)
    (joinHost : floorProjection.host (Fin.last intervals.priorRays.reverse.length) = openingProjection.host 0) :
    let reversedFirst := tunnelPhase first w.get (Fin.last w.length)
    let reversedWord := fun i : Fin w.length => (w.get i.rev).reverseTurn
    let outer := reverseRayRun intervals.tailRays intervals.tail
    let size := intervals.priorRays.reverse.length+1+count
    ∃ whole : JunctionInterval w.length size,
      whole.start = suffix.entry.rev.val+1 ∧
      whole.start+size = (reverseRayRun left pos.a).start+count ∧
      List.ofFn (whole.letters reversedWord) =
        valleyLabels intervals.priorRays.reverse ++ [Junction.west] ++ valleyLabels (left.reverse.take count) ∧
      ∃ route : outer.RayProjection whole layout.reverse,
        route.host 0 = Fin.last intervals.tailRays.reverse.length ∧
        route.host (Fin.last size) = openingProjection.host (Fin.last count) ∧
        route.StartWallExposedAt (Fin.last intervals.tailRays.reverse.length) ∧
        whole.start%2 = (outer.start+intervals.tailRays.reverse.length+1)%2 ∧
        tunnelPhase reversedFirst reversedWord (whole.gap 0) =
          tunnelPhase reversedFirst reversedWord (outer.gap (Fin.last intervals.tailRays.reverse.length)) := by
  let prior := reverseRayRun intervals.priorRays intervals.prior
  let outer := reverseRayRun intervals.tailRays intervals.tail
  let opening := reverseRayRun left pos.a
  let entry := suffix.entry.rev
  let depart := (terminal.junction edge).rev
  let turn := pos.e.rev
  let reversedWord := fun i : Fin w.length => (w.get i.rev).reverseTurn
  let reversedFirst := tunnelPhase first w.get (Fin.last w.length)
  obtain ⟨crossed,crossedAt,crossing,crossingStart,crossingFinish⟩ :=
    project_across_opening_of_exhausted_exterior_floor pos suffix intervals terminalLater departureRay floorProjection short
  obtain ⟨outerEnd,priorAt,page,entryInside,phase⟩ := reversed_tail_boundary intervals.tail intervals.prior layout
    intervals.tailAt intervals.priorAt entryRay departureRay aligned.page aligned.inner aligned.innerPhase
  have atOpening : opening.start = crossed.start+(intervals.priorRays.reverse.length+1) := by
    have openingBase : opening.start = w.length-(pos.a.start+left.length) := rfl
    have priorBase : prior.start = w.length-(intervals.prior.start+intervals.priorRays.length) := rfl
    have priorFit := intervals.prior.fits
    have offset := suffix.offset
    have before := suffix.entryAt
    have floorStart := pos.bBeg
    have exterior := intervals.priorAt
    have openingEnd := pos.aEnd
    simp only [intervals.prefixRead,List.length_append,List.length_singleton] at offset
    simp only [crossedAt,List.length_reverse,← show prior = reverseRayRun intervals.priorRays intervals.prior from rfl]
    omega
  obtain ⟨whole,wholeAt,route,begins,ends⟩ :=
    crossing.join openingProjection atOpening (crossingFinish.trans joinHost)
  have startAt : route.host 0 = Fin.last intervals.tailRays.reverse.length :=
    begins.trans (crossingStart.trans start)
  have readStart : whole.start = entry.val+1 := wholeAt.trans (crossedAt.trans priorAt)
  have readFirst : whole.gap 0 = prior.gap 0 := Fin.ext (by simp [JunctionInterval.gap,wholeAt,crossedAt,prior])
  have port : outer.gap (Fin.last intervals.tailRays.reverse.length) = depart.castSucc := Fin.ext outerEnd
  have isRay : (reversedWord depart).switchWalls = true := by
    simpa only [reversedWord,depart,Fin.rev_rev,Junction.switchWalls_reverseTurn] using departureRay
  have outside : ∀ a, (layout.reverse.wallRank (a,entry.castSucc)).val <
        (wallInterval layout.reverse.wallRank (outer.gap (Fin.last intervals.tailRays.reverse.length))).1 ∨
      (wallInterval layout.reverse.wallRank (outer.gap (Fin.last intervals.tailRays.reverse.length))).2 <
        (layout.reverse.wallRank (a,entry.castSucc)).val := by
    have ordered := layout.reverse.ordered entry.castSucc
    have separated := ray_tunnels_disjoint layout.reverse isRay
    change InsideTunnel (wallInterval layout.reverse.wallRank entry.castSucc)
      (wallInterval layout.reverse.wallRank depart.succ) at entryInside
    rw [port]
    intro a
    cases a <;> simp only [wallInterval,InsideTunnel,BelowTunnel] at entryInside separated ⊢ <;>
      rcases separated with lo | hi <;> omega
  have exposed : route.StartWallExposedAt (Fin.last intervals.tailRays.reverse.length) := by
    intro j odd leftHost rightHost a
    exact start_wall_clear_of_external_entry whole layout.reverse readStart _ j odd
      (leftHost ▸ route.contains j.castSucc) (rightHost ▸ route.contains j.succ) (outside _) a
  have face : tunnelPhase reversedFirst reversedWord (whole.gap 0) =
      tunnelPhase reversedFirst reversedWord (outer.gap (Fin.last intervals.tailRays.reverse.length)) :=
    readFirst.symm ▸ phase
  have startSide : whole.start%2 = (outer.start+intervals.tailRays.reverse.length+1)%2 := by
    change outer.start+intervals.tailRays.reverse.length = depart.val at outerEnd
    change depart.val%2 = entry.val%2 at page
    rw [readStart,outerEnd]
    omega
  have runAt : whole.start + (intervals.priorRays.reverse.length+1) = opening.start :=
    (congrArg (· + (intervals.priorRays.reverse.length+1)) wholeAt).trans atOpening.symm
  have readTurn : whole.start+intervals.priorRays.reverse.length = turn.val := by
    have openingBase : opening.start = w.length-(pos.a.start+left.length) := rfl
    have := pos.aEnd
    have := pos.e.isLt
    simp only [turn,Fin.val_rev]
    omega
  have wordRead : List.ofFn (whole.letters reversedWord) =
      valleyLabels intervals.priorRays.reverse ++ [Junction.west] ++ valleyLabels (left.reverse.take count) := by
    let priorRays := intervals.priorRays.reverse
    apply List.ext_getElem
    · have cap : count ≤ left.length := by simpa only [List.length_reverse] using within
      simp [valleyLabels,List.length_take,min_eq_left cap]
      omega
    · intro j lj rj
      simp only [List.getElem_ofFn,JunctionInterval.letters,Function.comp_apply]
      have jBound : j < priorRays.length+1+count := by simpa only [List.length_ofFn] using lj
      change whole.start+(priorRays.length+1) = opening.start at runAt
      change reversedWord (whole.junction ⟨j,jBound⟩) =
        (valleyLabels priorRays ++ [Junction.west] ++ valleyLabels (left.reverse.take count))[j]'rj
      by_cases before : j < priorRays.length
      · let i : Fin priorRays.length := ⟨j,before⟩
        have same : whole.junction ⟨j,jBound⟩ = prior.junction i := Fin.ext (by
          change whole.start+j = prior.start+j
          rw [wholeAt,crossedAt])
        rw [same,show reversedWord (prior.junction i) = _ from reverseRayRun_read _ _ intervals.priorReads i]
        have shortPrefix : j < (valleyLabels priorRays).length := by simpa [valleyLabels] using before
        have longPrefix : j < (valleyLabels priorRays ++ [Junction.west]).length := by
          simp only [List.length_append,List.length_singleton]
          omega
        rw [List.getElem_append_left longPrefix,List.getElem_append_left shortPrefix]
        simp only [valleyLabels,List.getElem_map]
        rfl
      · have afterPrior : priorRays.length ≤ j := Nat.le_of_not_gt before
        by_cases equal : j = priorRays.length
        · have same : whole.junction ⟨j,jBound⟩ = turn := Fin.ext (by
            change whole.start+j = turn.val
            exact equal ▸ readTurn)
          have west : reversedWord turn = .west := by
            change (w.get pos.e.rev.rev).reverseTurn = .west
            rw [Fin.rev_rev,pos.eKind]
            rfl
          rw [same,west]
          simp only [List.append_assoc,List.singleton_append]
          have pastPrefix : (valleyLabels priorRays).length ≤ j := by
            simpa only [valleyLabels,List.length_map] using afterPrior
          rw [List.getElem_append_right pastPrefix]
          have idx : j - (valleyLabels priorRays).length = 0 := by simp [valleyLabels,equal]
          simp only [idx,List.getElem_cons_zero]
        · have after : priorRays.length+1 ≤ j := by omega
          let i : Fin left.reverse.length := ⟨j-(priorRays.length+1),by omega⟩
          have same : whole.junction ⟨j,jBound⟩ = opening.junction i := Fin.ext (by
            change whole.start+j = opening.start+(j-(priorRays.length+1))
            omega)
          rw [same,show reversedWord (opening.junction i) = _ from reverseRayRun_read _ _ pos.readA i]
          have pastPrefix : (valleyLabels priorRays ++ [Junction.west]).length ≤ j := by
            simpa only [valleyLabels,List.length_map,List.length_append,List.length_singleton] using after
          rw [List.getElem_append_right pastPrefix]
          simp only [valleyLabels,List.getElem_map,List.getElem_take,List.length_append,
            List.length_map,List.length_singleton]
          rfl
  have wholeEnd : whole.start+(intervals.priorRays.reverse.length+1+count) = opening.start+count := by
    rw [wholeAt,atOpening]
    omega
  exact ⟨whole,readStart,wholeEnd,wordRead,route,startAt,ends,exposed,startSide,face⟩

/-- Reaching the terminal end through the opening run splits the terminal
tail into a match over the earlier floor and a match over the opening.
The opening turn shifts the balance passed between the matches. -/
theorem matched_tail_of_projection_through_opening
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
    {count : Nat} {within : count ≤ left.reverse.length}
    (openingProjection : (reverseRayRun intervals.tailRays intervals.tail).RayProjection
      ((reverseRayRun left pos.a).takePrefix count within) layout.reverse)
    (joinHost : floorProjection.host (Fin.last intervals.priorRays.reverse.length) = openingProjection.host 0)
    (finish : openingProjection.host (Fin.last count) = 0) :
    let face := tunnelPhase first w.get suffix.entry.castSucc
    let marker := if face then Ray.north else Ray.south
    let opening := (left.reverse.take count).map Ray.reflectRows
    ∃ near far : List Ray, ∃ cut : Int,
      intervals.tailRays = near ++ far ∧ Arrangable 0 cut near intervals.priorRays.reverse ∧
      Arrangable (-cut-marker.turn)
        (balance (intervals.priorRays.reverse ++ marker :: opening)-balance intervals.tailRays) far opening := by
  let outer := reverseRayRun intervals.tailRays intervals.tail
  let reversedWord := fun i : Fin w.length => (w.get i.rev).reverseTurn
  let reversedFirst := tunnelPhase first w.get (Fin.last w.length)
  obtain ⟨whole,readStart,_,wordRead,route,startAt,ends,exposed,startSide,face⟩ :=
    exposed_projection_through_opening pos suffix intervals terminalLater entryRay departureRay aligned
      floorProjection start short openingProjection joinHost
  have rays (j : Fin intervals.tailRays.reverse.length) : (reversedWord (outer.junction j)).switchWalls = true := by
    change ((w.get (outer.junction j).rev).reverseTurn).switchWalls = true
    rw [reverseRayRun_read intervals.tailRays intervals.tail intervals.tailReads]
    cases intervals.tailRays.reverse.get j <;> rfl
  have outerReads (j : Fin intervals.tailRays.reverse.length) :
      reversedWord (outer.junction j) = (intervals.tailRays.reverse.get j).junction :=
    reverseRayRun_read intervals.tailRays intervals.tail intervals.tailReads j
  have adjusted := route.adjusted_match_of_exposed_start rays startSide face startAt (ends.trans finish) exposed
  have fitted := adjusted.indexed_match_across_single_west outerReads wordRead
  have orientation : tunnelPhase reversedFirst reversedWord (whole.gap 0) =
      tunnelPhase first w.get suffix.entry.castSucc := by
    have gap : whole.gap 0 = suffix.entry.rev.succ := Fin.ext (by simpa [JunctionInterval.gap] using readStart)
    rw [show reversedFirst = _ from rfl,show reversedWord = _ from rfl,phase_reverse,gap]
    simp only [Fin.rev_succ,Fin.rev_rev]
  dsimp only at fitted
  change tunnelPhase (tunnelPhase first w.get (Fin.last w.length)) reversedWord (whole.gap 0) = _ at orientation
  rw [orientation,List.reverse_reverse] at fitted
  obtain ⟨placement,skips,labels,levels⟩ := fitted
  exact split_indexed_match_at_skipped_ray placement skips labels levels

end MapFolding.GluingCandidate
