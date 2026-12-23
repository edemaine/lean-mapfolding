import MapFolding.OpeningReturnWord
import MapFolding.OpeningReturnBalance
import MapFolding.TerminalReturnExpansion
import MapFolding.ShortcutOrderTransport
import MapFolding.ShortenedFloorEntry

/-! Apply a turn shortcut to the actual opening return of a four-turn valley. -/

namespace MapFolding.GluingCandidate

open JunctionInterval TunnelWallOrder RayMatching RayProjection StackAssembly

/-- Read the shortened word at the two cut indices. -/
private theorem read_opening_return_shortcut
    {w : List Junction} (left floor right ending : List Ray)
    (lead suffix : List Ray) (split : lead ++ suffix = floor)
    (read : w = valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++
      [Junction.west,Junction.east] ++ valleyLabels right ++ [Junction.east] ++ valleyLabels ending)
    (cut entry : Nat) (cutFits : cut ≤ left.length)
    (entryAt : entry+1 = left.length+1+lead.length) :
    w.take cut ++ Junction.east :: w.drop (entry+1) =
      valleyLabels (left.take cut) ++ [Junction.east] ++ valleyLabels suffix ++
        [Junction.west,Junction.east] ++ valleyLabels right ++ [Junction.east] ++ valleyLabels ending := by
  have labelsAppend (a b : List Ray) : valleyLabels (a ++ b) = valleyLabels a ++ valleyLabels b := by
    simp only [valleyLabels,List.map_append]
  have tailRead : w =
      (valleyLabels left ++ [Junction.east] ++ valleyLabels lead) ++
      (valleyLabels suffix ++ [Junction.west,Junction.east] ++ valleyLabels right ++
        [Junction.east] ++ valleyLabels ending) := by
    rw [read,← split,labelsAppend]
    simp only [List.append_assoc]
  have afterEntry : w.drop (entry+1) =
      valleyLabels suffix ++ [Junction.west,Junction.east] ++ valleyLabels right ++
        [Junction.east] ++ valleyLabels ending := by
    rw [tailRead]
    have prefixLength : (valleyLabels left ++ [Junction.east] ++ valleyLabels lead).length = entry+1 := by
      simp only [valleyLabels,List.length_append,List.length_map,List.length_singleton]
      exact entryAt.symm
    rw [← prefixLength]
    exact List.drop_left
  have atCut : w.take cut = valleyLabels (left.take cut) := by
    rw [read]
    simp only [List.append_assoc]
    rw [List.take_append_of_le_length (by simpa only [valleyLabels,List.length_map] using cutFits)]
    unfold valleyLabels
    exact List.map_take.symm
  simp only [atCut,afterEntry,List.append_assoc,List.cons_append,List.nil_append]

/-- Read the shortened word at the two cut indices and lift matches
through the rays removed on either side of the opening turn. -/
private theorem lift_opening_return_matches
    {w : List Junction} (left floor right ending : List Ray)
    (lead suffix : List Ray) (split : lead ++ suffix = floor)
    (read : w = valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++
      [Junction.west,Junction.east] ++ valleyLabels right ++ [Junction.east] ++ valleyLabels ending)
    (cut entry : Nat) (cutFits : cut ≤ left.length)
    (entryAt : entry+1 = left.length+1+lead.length) :
    let reduced := w.take cut ++ Junction.east :: w.drop (entry+1)
    (MatchedTerminalDeparture reduced ∨ DescentWithinFloorWindow reduced) →
      MatchedTerminalDeparture w ∨ DescentWithinFloorWindow w := by
  have reducedRead := read_opening_return_shortcut left floor right ending lead suffix split read
    cut entry cutFits entryAt
  dsimp only
  intro matched
  change MatchedTerminalDeparture (w.take cut ++ Junction.east :: w.drop (entry+1)) ∨
    DescentWithinFloorWindow (w.take cut ++ Junction.east :: w.drop (entry+1)) at matched
  have emptyAscent :
      valleyLabels (left.take cut) ++ [Junction.east] ++ valleyLabels suffix ++ [Junction.west] ++
        valleyLabels [] ++ [Junction.east] ++ valleyLabels right ++ [Junction.east] ++ valleyLabels ending =
      valleyLabels (left.take cut) ++ [Junction.east] ++ valleyLabels suffix ++ [Junction.west,Junction.east] ++
        valleyLabels right ++ [Junction.east] ++ valleyLabels ending := by
    simp only [valleyLabels,List.map_nil,List.append_assoc,List.singleton_append]
  rw [reducedRead,← emptyAscent] at matched
  rw [read]
  rcases matched with terminal | window
  · apply Or.inl
    simpa only [List.take_append_drop,split,valleyLabels,List.map_nil,List.append_assoc,
      List.singleton_append,List.nil_append] using
      terminal.expand_opening_turn (left.take cut) suffix [] right ending (left.drop cut) lead
  · apply Or.inr
    simpa only [List.take_append_drop,split,valleyLabels,List.map_nil,List.append_assoc,
      List.singleton_append,List.nil_append] using
      window.expand_opening_turn (left.take cut) suffix [] right ending (left.drop cut) lead

/-- A balanced return in the opening run gives a flat fold after
contracting the return to the opening turn when the retained bridge rays
clear the shortcut. The shorter word lifts both forms of terminal match. -/
theorem reduce_balanced_opening_return
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last : Ray}
    {layout : TunnelWallOrder first w.get}
    (read : w = valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++
      [Junction.west,Junction.east] ++ valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending)
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    {terminal : JunctionInterval w.length ending.length} {edge : Fin ending.length}
    (intervals : TerminalExteriorIntervals (word := w.get) suffix.entry terminal edge suffix.prefixRays)
    (terminalLater : pos.e.val < terminal.start)
    (departureInside : InsideTunnel
      (wallInterval layout.wallRank (terminal.junction edge).castSucc)
      (wallInterval layout.wallRank pos.v.castSucc))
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
      (Fin.last intervals.tailRays.reverse.length) ((reverseRayRun left pos.a).junction j).succ)
    (equal : balance intervals.priorRays = balance (left.reverse.take j.val))
    (clearBridge : let back := layout.reverse
      let entry := suffix.entry.rev
      let exit := (reverseRayRun left pos.a).junction j
      ∀ k : Fin w.length, (k < entry ∨ exit < k) → k.val%2 = entry.val%2 →
      ((InsideTunnel (wallInterval back.wallRank k.castSucc) (wallInterval back.wallRank exit.castSucc) ∧
          InsideTunnel (wallInterval back.wallRank k.succ) (wallInterval back.wallRank exit.succ)) ∨
        (InsideTunnel (wallInterval back.wallRank k.castSucc) (wallInterval back.wallRank exit.succ) ∧
          InsideTunnel (wallInterval back.wallRank k.succ) (wallInterval back.wallRank exit.castSucc))) →
      InsideTunnel (wallInterval back.wallRank k.castSucc) (wallInterval back.wallRank entry.castSucc) ∨
        InsideTunnel (wallInterval back.wallRank k.succ) (wallInterval back.wallRank entry.castSucc)) :
    let cut := ((reverseRayRun left pos.a).junction j).rev
    let reduced := w.take cut.val ++ Junction.east :: w.drop (suffix.entry.val+1)
    reduced.length < w.length ∧ FlatFoldable (Assignment.fromJunctions first reduced.get) ∧
      ((MatchedTerminalDeparture reduced ∨ DescentWithinFloorWindow reduced) →
        MatchedTerminalDeparture w ∨ DescentWithinFloorWindow w) ∧
      ∃ net, Arrangable 0 net (left.take cut.val).reverse suffix.rays := by
  let outer := reverseRayRun intervals.tailRays intervals.tail
  let word := fun k : Fin w.length => (w.get k.rev).reverseTurn
  let entry := suffix.entry.rev
  let exit := (reverseRayRun left pos.a).junction j
  let border := (terminal.junction edge).rev
  let reversedFirst := tunnelPhase first w.get (Fin.last w.length)
  have atLast : outer.ContainsGap layout.reverse (Fin.last intervals.tailRays.reverse.length) exit.castSucc :=
    finish ▸ openingProjection.contains (Fin.last j.val)
  obtain ⟨across,label⟩ := opening_ray_matches_departure_of_return pos suffix intervals terminalLater
    entryRay departureRay aligned j exitPage atLast leaves
  obtain ⟨_,_,nestedOfBalance,endPhase,_⟩ := opening_return_geometry pos suffix intervals terminalLater
    entryRay departureRay aligned floorProjection start short j openingProjection joinHost finish exitPage leaves
  obtain ⟨port,_,entryPage,outerEntry,_⟩ := reversed_tail_boundary intervals.tail intervals.prior layout
    intervals.tailAt intervals.priorAt entryRay departureRay aligned.page aligned.inner aligned.innerPhase
  have portGap : outer.gap (Fin.last intervals.tailRays.reverse.length) = border.castSucc := Fin.ext port
  have exitInner : InsideTunnel (wallInterval layout.reverse.wallRank exit.castSucc)
      (wallInterval layout.reverse.wallRank border.castSucc) := by
    simpa only [ContainsGap,portGap] using atLast
  have entryInner : InsideTunnel (wallInterval layout.reverse.wallRank entry.succ)
      (wallInterval layout.reverse.wallRank border.castSucc) := by
    change InsideTunnel (wallInterval layout.wallRank entry.succ.rev) (wallInterval layout.wallRank border.castSucc.rev)
    simpa only [entry,border,Fin.rev_succ,Fin.rev_castSucc,Fin.rev_rev] using aligned.outer
  have entryBeforeExit : entry < exit := by
    have openRead := reverseRayRun_junction left pos.a j
    change suffix.entry.rev.val < exit.val
    rw [show exit = _ from openRead]
    have beforeOpening : (pos.a.junction (j.cast List.length_reverse).rev).val < pos.e.val := by
      have edgeFits := ((j.cast List.length_reverse).rev).isLt
      have endAt := pos.aEnd
      change pos.a.start+((j.cast List.length_reverse).rev).val < pos.e.val
      omega
    have afterOpening : pos.e.val < suffix.entry.val := by
      have startAt := suffix.entryAt
      have offset := suffix.offset
      have floorAt := pos.bBeg
      have nonempty : 0 < suffix.prefixRays.length := by simp [intervals.prefixRead]
      omega
    have originalLt : pos.a.junction (j.cast List.length_reverse).rev < suffix.entry :=
      beforeOpening.trans afterOpening
    exact Fin.rev_lt_rev.mpr originalLt
  have phaseRead : tunnelPhase reversedFirst word entry.castSucc = tunnelPhase reversedFirst word exit.succ := by
    simp only [word,reversedFirst,phase_reverse,entry,Fin.rev_castSucc,Fin.rev_rev,Fin.rev_succ]
    exact endPhase
  have westNested : InsideTunnel (wallInterval layout.reverse.wallRank entry.succ)
      (wallInterval layout.reverse.wallRank exit.castSucc) := by
    change InsideTunnel (wallInterval layout.wallRank entry.succ.rev)
      (wallInterval layout.wallRank exit.castSucc.rev)
    simpa only [entry,exit,Fin.rev_succ,Fin.rev_castSucc,Fin.rev_rev] using nestedOfBalance.mp equal
  change w.get exit.rev = w.get (terminal.junction edge) at label
  have keptOrder := exists_order_of_opening_return_word layout.reverse entryBeforeExit entryPage exitPage
    (by simpa only [word,border,Fin.rev_rev,Junction.switchWalls_reverseTurn] using departureRay)
    (by simpa only [word,entry,Fin.rev_rev,Junction.switchWalls_reverseTurn] using entryRay)
    (by simpa only [word,label,Junction.switchWalls_reverseTurn] using departureRay)
    outerEntry entryInner exitInner across westNested phaseRead clearBridge
  dsimp only at keptOrder
  rw [show List.ofFn word = reverseWord w from ofFn_reversed_letters w] at keptOrder
  obtain ⟨backOrder,backCol,backLocation,backRank⟩ := keptOrder
  have cutOrdered : exit.rev < suffix.entry := by
    simpa only [entry,Fin.rev_rev] using Fin.rev_lt_rev.mpr entryBeforeExit
  obtain ⟨shortFirst,shortOrder,col,location,compares⟩ :=
    reverse_shortcut_order layout cutOrdered Junction.west
      (by simp only [entry,Fin.rev_rev]) backOrder backCol
      (by simpa only [entry,Fin.rev_rev] using backLocation) backRank
  have shorter : (w.take exit.rev.val ++ Junction.east :: w.drop (suffix.entry.val+1)).length < w.length := by
    have cutLt : exit.rev.val < suffix.entry.val := cutOrdered
    have inWord := suffix.entry.isLt
    simp only [List.length_append,List.length_cons,List.length_take,List.length_drop]
    omega
  have cutFits : exit.rev.val ≤ left.length := by
    have readCut := reverseRayRun_junction left pos.a j
    have cutIndex : exit.rev = pos.a.junction (j.cast List.length_reverse).rev := by
      rw [show exit = _ from readCut,Fin.rev_rev]
    have atStart := pos.aStart
    have rayFits := ((j.cast List.length_reverse).rev).isLt
    rw [cutIndex]
    change pos.a.start + ((j.cast List.length_reverse).rev).val ≤ left.length
    omega
  have entryAt : suffix.entry.val+1 = left.length+1+suffix.prefixRays.length := by
    rw [← suffix.entryAt,suffix.offset,pos.bStart]
  have reducedRead := read_opening_return_shortcut left floor (before ++ [last]) ending
    suffix.prefixRays suffix.rays suffix.split read exit.rev.val suffix.entry.val cutFits entryAt
  have cutInside : InsideTunnel (wallInterval layout.wallRank exit.rev.castSucc)
      (wallInterval layout.wallRank pos.v.castSucc) := by
    change InsideTunnel (wallInterval layout.wallRank exit.succ.rev)
      (wallInterval layout.wallRank border.succ.rev) at across
    simp only [border,Fin.rev_succ,Fin.rev_rev] at across
    exact ⟨departureInside.1.trans across.1,across.2.trans departureInside.2⟩
  refine ⟨shorter,?_,lift_opening_return_matches left floor (before ++ [last]) ending
    suffix.prefixRays suffix.rays suffix.split read exit.rev.val suffix.entry.val cutFits entryAt,?_⟩
  · have folded := (flatFoldable_iff_tunnelWallOrder _ _).mpr ⟨shortOrder⟩
    exact (flatFoldable_iff_word _ _ (Assignment.fromJunctions_decode _ _)).mpr
      ((flatFoldable_iff_word _ _ (Assignment.fromJunctions_decode _ _)).mp folded)
  · exact arrangable_of_retained_floor_suffix shortOrder pos suffix cutOrdered cutInside
      (List.length_take_of_le cutFits) reducedRead col location compares

end MapFolding.GluingCandidate
