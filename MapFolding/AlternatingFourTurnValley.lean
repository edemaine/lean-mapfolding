import MapFolding.ValleyThirdTurnStatic
import MapFolding.ValleyThirdTurn
import MapFolding.AnchoredValleySplice
import MapFolding.PeakDiagram

namespace MapFolding.GluingCandidate

open List RayDiagram RayMatching StackAssembly

private theorem reverse_labels (labels : List Ray) :
    reverseWord (valleyLabels labels) = valleyLabels labels.reverse := by
  unfold reverseWord valleyLabels
  rw [← List.map_reverse, List.map_map]
  apply List.map_congr_left
  intro ray _
  cases ray <;> rfl

private theorem alternating_four_turn_matches_of_nested_projection (first : Bool)
    (left middle ascent right finish : List Ray)
    (openingMarked : left ≠ []) (middleMarked : middle ≠ []) (ascentMarked : ascent ≠ [])
    (noFar : ¬ ∃ net, Arrangable 0 net finish right.reverse) :
    let triple := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
      valleyLabels ascent ++ [Junction.east] ++ valleyLabels right
    let w := triple ++ ([Junction.west] ++ valleyLabels finish)
    FlatFoldable (Assignment.fromJunctions first w.get) →
      EastWestEastMatches left middle ascent right := by
  intro triple w folded
  obtain ⟨layout⟩ := (flatFoldable_iff_tunnelWallOrder first w.get).mp folded
  obtain ⟨forward⟩ := three_turn_ray_positions (w := w) (trailing := [Junction.west] ++ valleyLabels finish)
    left middle ascent right (by simp only [w, triple, List.append_assoc])
  let v := reverseWord w
  obtain ⟨backLayout, ranks⟩ := exists_reverseWord_with_ranks layout (v := v) rfl
  let arms := valleyLabels finish.reverse ++ [Junction.east] ++ valleyLabels right.reverse ++ [Junction.west] ++
    valleyLabels ascent.reverse ++ [Junction.east] ++ valleyLabels middle.reverse
  have backRead : v = arms ++ ([Junction.west] ++ valleyLabels left.reverse) := by
    simp only [v, w, triple, arms, reverseWord_append, reverse_labels,
      show reverseWord [.west] = [.east] from rfl, show reverseWord [.east] = [.west] from rfl,
      List.append_assoc]
  obtain ⟨back⟩ := three_turn_ray_positions (w := v) (trailing := [Junction.west] ++ valleyLabels left.reverse)
    finish.reverse right.reverse ascent.reverse middle.reverse (by
      simpa only [arms, List.append_assoc] using backRead)
  rcases three_turn_projection_or_nested_crossings back backLayout
      (by simpa only [List.length_reverse] using List.length_pos_of_ne_nil ascentMarked) with
    ⟨_, net, matchFar⟩ | ⟨nested⟩
  · exact (noFar ⟨net, by simpa only [List.reverse_reverse] using matchFar⟩).elim
  obtain ⟨nested⟩ := nested
  obtain ⟨lastWest, westIdx, westKind⟩ := turn_at_append (w := v) (pre := arms)
    (turn := .west) (post := valleyLabels left.reverse) backRead
  obtain ⟨opening, openingAt, readOpening⟩ := ray_interval_of_append
    (w := v) (pre := arms ++ [Junction.west]) (rays := left.reverse) (post := [])
    (by simpa only [List.append_nil, List.append_assoc] using backRead)
  have openingStart : opening.start = lastWest.val + 1 := by simp [openingAt, westIdx]
  have rays {q : List Ray} {i : JunctionInterval w.length q.length}
      (reads : ∀ k, w.get (i.junction k) = (q.get k).junction) (k : Fin q.length) :
      (w.get (i.junction k)).switchWalls = true := by
    rw [reads]
    cases q.get k <;> rfl
  let span : JunctionInterval v.length w.length := ⟨0, by simp [v]⟩
  have wallRank (p : Wall w.length) :
      (backLayout.wallRank (span.wall p)).val = (layout.reverse.wallRank p).val := by
    have atWall : span.wall p =
        (p.1, p.2.cast (congrArg (· + 1) (reverseWord_length w).symm)) :=
      Prod.ext rfl (Fin.ext (by simp [span, JunctionInterval.wall, JunctionInterval.gap]))
    rw [atWall]
    simpa only [Fin.rev_rev, TunnelWallOrder.reverse] using ranks p.1 p.2.rev
  have compares (p q : Wall w.length) :
      (backLayout.wallRank (span.wall p)).val < (backLayout.wallRank (span.wall q)).val ↔
        (layout.reverse.wallRank p).val < (layout.reverse.wallRank q).val := by
    rw [wallRank p, wallRank q]
  have bStart : back.d.start = finish.length + right.length + ascent.length + 3 := by
    have := back.bStart
    have := back.bEnd
    have := back.cBeg
    have := back.cEnd
    have := back.dBeg
    simp only [List.length_reverse] at *
    omega
  have cStart : back.c.start = finish.length + right.length + 2 := by
    have := back.bStart
    have := back.bEnd
    have := back.cBeg
    simp only [List.length_reverse] at *
    omega
  have westVal : lastWest.val = finish.length + right.length + ascent.length + middle.length + 3 := by
    simp only [westIdx, arms, valleyLabels, List.length_append, List.length_map, List.length_reverse,
      List.length_cons, List.length_nil]
    omega
  have reflectedWest : span.gap forward.e.castSucc.rev = lastWest.succ := by
    apply Fin.ext
    have := forward.aStart
    have := forward.aEnd
    simp only [span, JunctionInterval.gap, Nat.zero_add, Fin.val_rev, Fin.val_castSucc, Fin.val_succ, westVal,
      w, triple, valleyLabels, List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega
  have reflectedOpening : span.gap forward.e.succ.rev = lastWest.castSucc := by
    have values := congrArg Fin.val reflectedWest
    apply Fin.ext
    simp only [span, JunctionInterval.gap, Nat.zero_add, Fin.val_rev, Fin.val_castSucc,
      Fin.val_succ] at values ⊢
    have := forward.e.isLt
    omega
  have reflectedFinal : span.gap forward.v.succ.rev = back.u.castSucc := by
    have front := forward.aStart
    have next := forward.aEnd
    have bBeg := forward.bBeg
    have bEnd := forward.bEnd
    have cBeg := forward.cBeg
    have cEnd := forward.cEnd
    have backStart := back.bStart
    have backEnd := back.bEnd
    apply Fin.ext
    simp only [span, JunctionInterval.gap, Nat.zero_add, Fin.val_rev, Fin.val_castSucc, Fin.val_succ,
      w, triple, valleyLabels, List.length_append, List.length_map, List.length_cons,
      List.length_nil, List.length_reverse] at backStart backEnd ⊢
    omega
  have longerOfInside :
      InsideTunnel (wallInterval layout.wallRank forward.e.succ)
        (wallInterval layout.wallRank forward.v.succ) → middle.length < right.length := by
    intro opensInside
    have countLe := nested.crossings.within
    have used := nested.crossings.throughDescent.length_le_of_forward_endpoints
      nested.crossings.atStart nested.crossings.atEnd
    have split := congrArg List.length nested.split
    simp only [List.length_reverse, List.length_append] at split used
    by_contra! lengths
    have countAll : nested.crossings.count = nested.tail.length := by omega
    have floorPort : (nested.floor.takePrefix nested.crossings.count countLe).gap
        (Fin.last nested.crossings.count) = back.u.castSucc :=
      Fin.ext (by simpa only [JunctionInterval.gap, JunctionInterval.takePrefix, Fin.val_last,
        Fin.val_castSucc, countAll] using nested.floorEnd)
    have openingPort : back.d.gap (Fin.last middle.reverse.length) = lastWest.castSucc :=
      Fin.ext (by simp only [JunctionInterval.gap, Fin.val_last, Fin.val_castSucc, bStart, westVal,
        List.length_reverse]; omega)
    have opposite := nested.crossings.throughDescent.contains (Fin.last nested.crossings.count)
    rw [nested.crossings.atEnd, JunctionInterval.ContainsGap, floorPort, openingPort] at opposite
    have frontInside :
        (backLayout.wallRank (span.wall (false, forward.v.succ.rev))).val <
          (backLayout.wallRank (span.wall (false, forward.e.succ.rev))).val :=
      (compares _ _).mpr (by simpa only [wallInterval, TunnelWallOrder.reverse, Fin.rev_rev] using opensInside.1)
    change (backLayout.wallRank (false, span.gap forward.v.succ.rev)).val <
      (backLayout.wallRank (false, span.gap forward.e.succ.rev)).val at frontInside
    rw [reflectedFinal, reflectedOpening] at frontInside
    exact Nat.lt_asymm frontInside opposite.1
  have aligns {cLen bLen : Nat} (cSize : cLen = ascent.length) (bSize : bLen = middle.length)
      (c : JunctionInterval v.length cLen) (b : JunctionInterval v.length bLen)
      (cAt : c.start = finish.length + right.length + 2)
      (bAt : b.start = finish.length + right.length + ascent.length + 3)
      (backward : c.RayProjection b backLayout) (begins : backward.host 0 = Fin.last cLen) :
      c.ContainsGap backLayout (backward.host (Fin.last bLen)) lastWest.succ := by
    subst cLen
    subst bLen
    have cForward : forward.c.start = left.length + middle.length + 2 := by
      have := forward.bStart
      have := forward.bEnd
      have := forward.cBeg
      omega
    have reflectedC : (forward.c.reversed.shiftedInto span).start = finish.length + right.length + 2 := by
      change 0 + (w.length - (forward.c.start + ascent.length)) = _
      simp only [cForward, Nat.zero_add, w, triple, valleyLabels, List.length_append, List.length_map,
        List.length_cons, List.length_nil]
      omega
    have reflectedB : (forward.b.reversed.shiftedInto span).start =
        finish.length + right.length + ascent.length + 3 := by
      change 0 + (w.length - (forward.b.start + middle.length)) = _
      simp only [forward.bStart, Nat.zero_add, w, triple, valleyLabels, List.length_append, List.length_map,
        List.length_cons, List.length_nil]
      omega
    have cSame : c = forward.c.reversed.shiftedInto span := by
      have same := cAt.trans reflectedC.symm
      cases c
      exact (JunctionInterval.mk.injEq _ _ _ _).mpr same
    have bSame : b = forward.b.reversed.shiftedInto span := by
      have same := bAt.trans reflectedB.symm
      cases b
      exact (JunctionInterval.mk.injEq _ _ _ _).mpr same
    subst c
    subst b
    let reverseRoute := JunctionInterval.RayProjection.of_shift forward.c.reversed span compares backward
    let route := reverseRoute.unreverse
    have ends : route.host (Fin.last middle.length) = 0 := by
      change (backward.host (Fin.last middle.length).rev).rev = 0
      rw [Fin.rev_last, begins, Fin.rev_last]
    have inside := JunctionInterval.ascent_hosts_opening_east_of_descent_order
      forward.b forward.c forward.d layout (List.length_pos_of_ne_nil ascentMarked)
      (rays forward.readB) (rays forward.readC) (rays forward.readD)
      forward.eKind forward.uKind forward.vKind forward.bBeg forward.bEnd forward.cBeg
      forward.cEnd forward.dBeg longerOfInside route ends
    have reflectedHost : span.gap (forward.c.gap (route.host 0)).rev =
        (forward.c.reversed.shiftedInto span).gap (backward.host (Fin.last middle.length)) := by
      simp only [JunctionInterval.shiftedInto_gap, JunctionInterval.reversed_gap,
        JunctionInterval.RayProjection.unreverse, JunctionInterval.RayProjection.of_shift, route,
        reverseRoute, Fin.rev_zero]
    change InsideTunnel (wallInterval backLayout.wallRank lastWest.succ)
      (wallInterval backLayout.wallRank
        ((forward.c.reversed.shiftedInto span).gap (backward.host (Fin.last middle.length))))
    rw [← reflectedWest, ← reflectedHost]
    simp only [JunctionInterval.ContainsGap, InsideTunnel, wallInterval] at inside ⊢
    exact ⟨(compares (false, (forward.c.gap (route.host 0)).rev) (false, forward.e.castSucc.rev)).mpr
        (by simpa only [TunnelWallOrder.reverse, Fin.rev_rev] using inside.1),
      (compares (true, forward.e.castSucc.rev) (true, (forward.c.gap (route.host 0)).rev)).mpr
        (by simpa only [TunnelWallOrder.reverse, Fin.rev_rev] using inside.2)⟩
  have inside := aligns List.length_reverse List.length_reverse back.c back.d cStart bStart
    nested.crossings.descentHosts nested.crossings.descentBegins
  have ascentRays (k : Fin ascent.reverse.length) : (v.get (back.c.junction k)).switchWalls = true := by
    rw [back.readC]
    cases ascent.reverse.get k <;> rfl
  have descentEnd : back.d.start + middle.reverse.length = lastWest.val := by
    simp only [bStart, westVal, List.length_reverse]
    omega
  obtain ⟨beforeB, underA, underB, beyondD, firstRead, lastRead, openFit, descentFit, ascentFit⟩ :=
    JunctionInterval.arrangable_of_nested_valley_of_opening_inside opening nested.crossings readOpening back.readD
      ascentRays (by simpa only [List.length_reverse] using List.length_pos_of_ne_nil openingMarked)
      (by simpa only [List.length_reverse] using List.length_pos_of_ne_nil middleMarked) back.vKind westKind
      back.cEnd back.dBeg descentEnd openingStart inside
  exact ⟨beforeB, underA, nested.before, underB, beyondD, firstRead,
    nested.split.trans (congrArg (nested.before ++ ·) lastRead),
    by simpa only [List.reverse_reverse] using openFit, descentFit,
    by simpa only [List.reverse_reverse] using ascentFit⟩

/-- The four alternating turns, with the ray runs in traversal order. -/
def alternatingFourTurnWord (left middle ascent right finish : List Ray) : List Junction :=
  (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
    valleyLabels ascent ++ [Junction.east] ++ valleyLabels right) ++ ([Junction.west] ++ valleyLabels finish)

private theorem reverse_alternatingFourTurnWord (left middle ascent right finish : List Ray) :
    reverseWord (alternatingFourTurnWord left middle ascent right finish) =
      alternatingFourTurnWord finish.reverse right.reverse ascent.reverse middle.reverse left.reverse := by
  simp only [alternatingFourTurnWord, reverseWord_append, reverse_labels,
    show reverseWord [.east] = [.west] from rfl, show reverseWord [.west] = [.east] from rfl,
    List.append_assoc]

private theorem ray_labels_no_east {rays : List Ray} : Junction.east ∉ valleyLabels rays := by
  intro mem
  obtain ⟨ray, _, eq⟩ := List.mem_map.mp mem
  cases ray <;> cases eq

private theorem accepted_of_alternating_four_turns_of_two_matches (first : Bool)
    {left middle ascent right finish : List Ray} (openingMarked : left ≠ []) (finishMarked : finish ≠ [])
    {leftNet rightNet : Int} (leftFit : Arrangable 0 leftNet left.reverse middle)
    (rightFit : Arrangable 0 rightNet finish right.reverse) :
    solveWordCached (alternatingFourTurnWord left middle ascent right finish) = true := by
  have bridge : ¬ [Junction.east, Junction.west] <+ valleyLabels ascent := by
    intro h
    exact ray_labels_no_east (h.subset (by simp))
  have both := accepted_and_folded_of_opposite_anchored_valleys first
    (right := finish.reverse) (rightMiddle := right.reverse)
    openingMarked (by simpa using finishMarked)
    leftFit (by simpa only [List.reverse_reverse] using rightFit) (valleyLabels ascent) bridge
  simpa only [alternatingFourTurnWord, reverseWord_append, reverse_labels, List.reverse_reverse,
    show reverseWord [.east] = [.west] from rfl, show reverseWord [.west] = [.east] from rfl,
    List.append_assoc] using both.1

private theorem accepted_of_alternating_four_turn_extreme
    {left middle ascent right finish : List Ray} {before : List Run} {last : Run}
    (valid : check (before ++ [last]) = true)
    (read : word (before ++ [last]) = valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
      valleyLabels ascent ++ [Junction.east] ++ valleyLabels right)
    (outside : ∀ s ∈ before, if last.forward then s.right < last.finish else last.finish < s.left) :
    solveWordCached (alternatingFourTurnWord left middle ascent right finish) = true := by
  have noEast : Junction.east ∉ [Junction.west] ++ valleyLabels finish := by
    simp [ray_labels_no_east]
  obtain ⟨pre, final, checked, spelling, _⟩ :=
    check_append_no_east_of_extreme_finish valid outside ([Junction.west] ++ valleyLabels finish) noEast
  exact (AcceptedGap.solveWordCached_iff_diagram _).mpr
    ⟨pre ++ [final], by simpa only [alternatingFourTurnWord, read] using spelling, checked⟩

private theorem solveWordCached_complete_of_nested_alternating_four_turns (first : Bool)
    (left middle ascent right finish : List Ray)
    (openingMarked : left ≠ []) (middleMarked : middle ≠ []) (ascentMarked : ascent ≠ [])
    (noFar : ¬ ∃ net, Arrangable 0 net finish right.reverse)
    (folded : FlatFoldable
      (Assignment.fromJunctions first (alternatingFourTurnWord left middle ascent right finish).get)) :
    solveWordCached (alternatingFourTurnWord left middle ascent right finish) = true := by
  have fits := alternating_four_turn_matches_of_nested_projection first left middle ascent right finish
    openingMarked middleMarked ascentMarked noFar folded
  obtain ⟨before, last, valid, read, outside⟩ :=
    (east_west_east_extreme_finish_iff_matches left middle ascent right openingMarked).mpr fits
  exact accepted_of_alternating_four_turn_extreme valid read outside

/-- Every alternating E-W-E-W word with nonempty ray runs is complete.
An unmatched outer arm forces a nested projection in the other traversal. -/
theorem solveWordCached_complete_of_alternating_four_turns (first : Bool)
    (left middle ascent right finish : List Ray)
    (openingMarked : left ≠ []) (middleMarked : middle ≠ []) (ascentMarked : ascent ≠ [])
    (rightMarked : right ≠ []) (finishMarked : finish ≠ [])
    (folded : FlatFoldable
      (Assignment.fromJunctions first (alternatingFourTurnWord left middle ascent right finish).get)) :
    solveWordCached (alternatingFourTurnWord left middle ascent right finish) = true := by
  let w := alternatingFourTurnWord left middle ascent right finish
  by_cases far : ∃ net, Arrangable 0 net finish right.reverse
  · by_cases near : ∃ net, Arrangable 0 net left.reverse middle
    · obtain ⟨leftNet, leftFit⟩ := near
      obtain ⟨rightNet, rightFit⟩ := far
      exact accepted_of_alternating_four_turns_of_two_matches first openingMarked finishMarked leftFit rightFit
    · have back := reverse_alternatingFourTurnWord left middle ascent right finish
      have foldedBack : FlatFoldable (Assignment.fromJunctions first (reverseWord w).get) :=
        (flatFoldable_iff_reverseWord first w).mp folded
      have accepted := solveWordCached_complete_of_nested_alternating_four_turns first
        finish.reverse right.reverse ascent.reverse middle.reverse left.reverse
        (by simpa using finishMarked)
        (by simpa using rightMarked)
        (by simpa using ascentMarked)
        (by simpa only [List.reverse_reverse] using near) (back ▸ foldedBack)
      exact (solveWordCached_reverseWord w).symm ▸ (back.symm ▸ accepted)
  · exact solveWordCached_complete_of_nested_alternating_four_turns first left middle ascent right finish
      openingMarked middleMarked ascentMarked far folded

private theorem accepted_of_unmarked_ascent_and_matches {left middle right finish suffix : List Ray}
    (marked : left ≠ []) (part : suffix <:+ right.reverse) (zero : balance suffix = 0)
    {leftNet rightNet : Int} (leftFit : Arrangable 0 leftNet left.reverse middle)
    (rightFit : Arrangable 0 rightNet middle.reverse suffix) (middleMarked : middle ≠ []) :
    solveWordCached (alternatingFourTurnWord left middle [] right finish) = true := by
  obtain ⟨pre, rightRead⟩ := part
  obtain ⟨before, ray, beyond, suffixRead, paired⟩ :=
    rightFit.prefix_ending_at_match (by simpa using middleMarked)
  have rightSplit : right.reverse = pre ++ ((before ++ [ray]) ++ beyond) := by
    rw [← suffixRead, rightRead]
  have upper : Arrangable 0 0 ([] : List Ray) (middle.reverse ++ beyond) := by
    apply Arrangable.done
    rw [suffixRead, balance_append, paired.total_balance] at zero
    simpa only [balance_append, Int.zero_add, Int.add_zero] using zero
  obtain ⟨headRuns, last, checked, read, extreme⟩ := exists_extreme_finish_of_unmarked_ascent_matches
    left pre (before ++ [ray]) beyond middle.reverse marked
    (by simpa only [List.reverse_reverse] using leftFit) paired upper
  rw [← rightSplit, List.reverse_reverse, List.reverse_reverse] at read
  exact accepted_of_alternating_four_turn_extreme checked
    (by simpa only [valleyLabels, List.map_nil, List.append_nil, List.append_assoc,
      List.cons_append, List.nil_append] using read) extreme

/-- The two traversals also give completeness when the central ascent
has no rays. The nested alternatives cannot both hold because they would
put the first tunnels of the descents strictly inside each other. -/
theorem solveWordCached_complete_of_alternating_four_turns_unmarked_ascent (first : Bool)
    (left middle right finish : List Ray) (leftMarked : left ≠ []) (middleMarked : middle ≠ [])
    (rightMarked : right ≠ []) (finishMarked : finish ≠ [])
    (folded : FlatFoldable (Assignment.fromJunctions first
      (alternatingFourTurnWord left middle [] right finish).get)) :
    solveWordCached (alternatingFourTurnWord left middle [] right finish) = true := by
  let w := alternatingFourTurnWord left middle [] right finish
  let v := alternatingFourTurnWord finish.reverse right.reverse [] middle.reverse left.reverse
  have reverseRead : reverseWord w = v := reverse_alternatingFourTurnWord left middle [] right finish
  obtain ⟨layout⟩ := (flatFoldable_iff_tunnelWallOrder first w.get).mp folded
  obtain ⟨backLayout, ranks⟩ := exists_reverseWord_with_ranks layout reverseRead
  obtain ⟨forward⟩ := three_turn_ray_positions (w := w) (trailing := [Junction.west] ++ valleyLabels finish)
    left middle [] right (by simp only [w, alternatingFourTurnWord, List.append_assoc])
  obtain ⟨back⟩ := three_turn_ray_positions (w := v) (trailing := [Junction.west] ++ valleyLabels left.reverse)
    finish.reverse right.reverse [] middle.reverse (by simp only [v, alternatingFourTurnWord, List.append_assoc])
  have readBack := back.unmarked_matches backLayout (by simpa using middleMarked)
  rcases forward.unmarked_matches layout rightMarked with ⟨leftNet, leftFit⟩ |
      ⟨forwardSuffix, forwardPart, forwardZero, ⟨forwardNet, forwardFit⟩, forwardBound, forwardEq⟩
  · rcases readBack with ⟨rightNet, rightFit⟩ |
        ⟨backSuffix, backPart, backZero, ⟨backNet, backFit⟩, _, _⟩
    · exact accepted_of_alternating_four_turns_of_two_matches first leftMarked finishMarked leftFit
        (by simpa only [List.reverse_reverse] using rightFit)
    · exact accepted_of_unmarked_ascent_and_matches leftMarked backPart backZero leftFit backFit middleMarked
  · rcases readBack with ⟨rightNet, rightFit⟩ |
        ⟨_, _, _, _, backBound, backEq⟩
    · have accepted : solveWordCached v = true := accepted_of_unmarked_ascent_and_matches
        (by simpa using finishMarked)
        (by simpa only [List.reverse_reverse] using forwardPart) forwardZero rightFit
        (by simpa only [List.reverse_reverse] using forwardFit)
        (by simpa using rightMarked)
      exact (solveWordCached_reverseWord w).symm ▸ (reverseRead.symm ▸ accepted)
    · exfalso
      have equal : right.length = middle.length :=
        forwardBound.antisymm (by simpa only [List.length_reverse] using backBound)
      have frontInside := (forwardEq equal).1
      have backInside := (backEq (by simpa only [List.length_reverse] using equal.symm)).2
      let reflect (p : Fin (w.length + 1)) : Fin (v.length + 1) :=
        p.rev.cast (congrArg (· + 1) ((reverseWord_length w).symm.trans (congrArg List.length reverseRead)))
      have reflectedIndex (p : Fin (w.length + 1)) : (reflect p).val = w.length - p.val := by
        change w.length + 1 - (p.val + 1) = _
        omega
      have size : w.length = left.length + middle.length + right.length + finish.length + 4 := by
        simp only [w, alternatingFourTurnWord, valleyLabels, List.length_append, List.length_map,
          List.length_cons, List.length_nil]
        omega
      have leftPort : reflect forward.e.succ = back.d.gap (Fin.last middle.reverse.length) := by
        have opening := forward.aStart
        have openingEnd := forward.aEnd
        have backFloor := back.bStart
        have backFloorEnd := back.bEnd
        have backAscent := back.cBeg
        have backAscentEnd := back.cEnd
        have backDescent := back.dBeg
        apply Fin.ext
        rw [reflectedIndex]
        simp only [Fin.val_succ, JunctionInterval.gap, Fin.val_last, List.length_reverse]
        simp only [List.length_nil, List.length_reverse] at backFloor backFloorEnd backAscentEnd
        have := forward.e.isLt
        omega
      have rightPort : reflect forward.v.succ = back.u.castSucc := by
        have frontFloor := forward.bStart
        have frontFloorEnd := forward.bEnd
        have frontAscent := forward.cBeg
        have frontAscentEnd := forward.cEnd
        have backFloor := back.bStart
        have backFloorEnd := back.bEnd
        apply Fin.ext
        rw [reflectedIndex]
        simp only [Fin.val_succ, Fin.val_castSucc]
        simp only [List.length_nil, List.length_reverse] at frontAscentEnd backFloor backFloorEnd
        have := forward.v.isLt
        omega
      rw [JunctionInterval.ContainsGap, ← leftPort, ← rightPort] at backInside
      have smaller := backInside.1
      change (backLayout.wallRank (false, reflect forward.e.succ)).val <
        (backLayout.wallRank (false, reflect forward.v.succ)).val at smaller
      rw [show (backLayout.wallRank (false, reflect forward.e.succ)).val =
          (layout.wallRank (false, forward.e.succ)).val from ranks false forward.e.succ,
        show (backLayout.wallRank (false, reflect forward.v.succ)).val =
          (layout.wallRank (false, forward.v.succ)).val from ranks false forward.v.succ] at smaller
      exact Nat.lt_asymm frontInside.1 smaller

/-- Four alternating E-W-E-W turns with marked outer runs and descents. -/
def AlternatingFourTurnValley (w : List Junction) : Prop :=
  ∃ left middle ascent right finish : List Ray,
    left ≠ [] ∧ middle ≠ [] ∧ right ≠ [] ∧ finish ≠ [] ∧
    w = alternatingFourTurnWord left middle ascent right finish

theorem AlternatingFourTurnValley.complete {w : List Junction} (shape : AlternatingFourTurnValley w)
    (first : Bool) (folded : FlatFoldable (Assignment.fromJunctions first w.get)) :
    solveWordCached w = true := by
  obtain ⟨left, middle, ascent, right, finish, openingMarked, middleMarked, rightMarked,
    finishMarked, rfl⟩ := shape
  by_cases empty : ascent = []
  · subst ascent
    exact solveWordCached_complete_of_alternating_four_turns_unmarked_ascent first left middle right finish
      openingMarked middleMarked rightMarked finishMarked folded
  · exact solveWordCached_complete_of_alternating_four_turns first left middle ascent right finish
      openingMarked middleMarked empty rightMarked finishMarked folded

/-- The highest opening run of a nested valley can join a cone of west turns. -/
theorem solveWordCached_of_nested_valley_after_west_turns
    (leading : List Junction) (noEast : .east ∉ leading)
    (left pre under beyond ascent right : List Ray)
    (fitLast : Arrangable 0 0 right under)
    (fitAscent : Arrangable 0 0 ascent.reverse (right ++ beyond)) :
    solveWordCached (leading ++ (valleyLabels left ++ [Junction.east] ++
      valleyLabels (pre ++ (under ++ beyond)) ++ [Junction.west] ++ valleyLabels ascent ++
      [Junction.east] ++ valleyLabels right)) = true := by
  let core := valleyLabels left ++ [Junction.east] ++ valleyLabels (pre ++ (under ++ beyond)) ++
    [Junction.west] ++ valleyLabels ascent ++ [Junction.east] ++ valleyLabels right
  obtain ⟨floor, foot, entry, far, middle, last, checked, reads, _⟩ :=
    exists_positioned_three_turn_rays_of_nested_match left pre under beyond ascent right fitLast fitAscent
  obtain ⟨past, roof, valid, backwards, high⟩ := exists_check_reverseWord_of_highest_start checked (by
    intro r mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact (by decide : 0 < 3)
    · exact (by decide : 2 < 3)
    · exact (by decide : 1 < 3))
  have noWest : .west ∉ reverseWord leading := by
    intro mem
    obtain ⟨j, hj, eq⟩ := List.mem_map.mp mem
    have east : j = .east := by cases j <;> simp_all [Junction.reverseTurn]
    exact noEast (east ▸ List.mem_reverse.mp hj)
  obtain ⟨runs, good, wordRead⟩ := exists_check_append_no_west_of_highest_finish valid high
    (reverseWord leading) noWest
  change solveWordCached (leading ++ core) = true
  rw [← solveWordCached_reverseWord (leading ++ core)]
  exact (AcceptedGap.solveWordCached_iff_diagram _).mpr
    ⟨runs, by rw [reverseWord_append leading core, wordRead, backwards, reads], good⟩

private theorem opening_match_or_accepted_of_valley_after_west_turns (first : Bool)
    (leading : List Junction) (noEast : .east ∉ leading)
    (left middle ascent right : List Ray) (marked : right ≠ []) :
    let w := leading ++ (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
      valleyLabels ascent ++ [Junction.east] ++ valleyLabels right)
    FlatFoldable (Assignment.fromJunctions first w.get) →
      solveWordCached w = true ∨ ∃ v, Arrangable 0 v left.reverse middle := by
  intro w folded
  by_cases empty : left = []
  · subst left
    exact Or.inr ⟨balance middle, .done (by simp)⟩
  let core := valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
    valleyLabels ascent ++ [Junction.east] ++ valleyLabels right
  have source : FlatFoldable (Assignment.fromJunctions first (leading ++ (core ++ [])).get) := by
    rw [List.append_nil]
    exact folded
  have part := flatFoldable_of_factor first leading core [] source
  rcases three_turn_rays_matches_of_flatFoldable first left middle ascent right empty marked part with
    fit | ⟨pre, under, beyond, read, fitLast, fitAscent⟩
  · exact Or.inr fit
  · exact Or.inl (by
      change solveWordCached (leading ++ core) = true
      simp only [core, read]
      exact solveWordCached_of_nested_valley_after_west_turns leading noEast left pre under beyond ascent right
        fitLast fitAscent)

/-- Each E-W-E suffix following a west cone has an anchored opening match
into its floor when its final arm has rays. -/
def WestLeadingValleyOpeningMatches (w : List Junction) : Prop :=
  ∀ (leading : List Junction) (left middle ascent right : List Ray),
    w = leading ++ (valleyLabels left ++ [Junction.east] ++ valleyLabels middle ++ [Junction.west] ++
      valleyLabels ascent ++ [Junction.east] ++ valleyLabels right) →
    .east ∉ leading → right ≠ [] → ∃ v, Arrangable 0 v left.reverse middle

theorem WestLeadingValleyOpeningMatches.of_flatFoldable_of_rejected {w : List Junction} (first : Bool)
    (folded : FlatFoldable (Assignment.fromJunctions first w.get)) (rejected : solveWordCached w ≠ true) :
    WestLeadingValleyOpeningMatches w := by
  intro leading left middle ascent right read noEast marked
  subst w
  exact (opening_match_or_accepted_of_valley_after_west_turns first leading noEast left middle ascent right
    marked folded).resolve_left rejected

/-- In an unresolved W-E-W-E word, each inner arm must match into the
central floor starting from its own turn. A nested match in either
reading direction suffices for acceptance. -/
theorem opening_matches_or_accepted_of_west_east_west_east (first : Bool)
    (left down floor up right : List Ray) (leftMarked : left ≠ []) (rightMarked : right ≠ []) :
    let w := valleyLabels left ++ [Junction.west] ++ valleyLabels down ++ [Junction.east] ++ valleyLabels floor ++
      [Junction.west] ++ valleyLabels up ++ [Junction.east] ++ valleyLabels right
    FlatFoldable (Assignment.fromJunctions first w.get) → solveWordCached w = true ∨
      ((∃ v, Arrangable 0 v down.reverse floor) ∧ ∃ v, Arrangable 0 v up floor.reverse) := by
  intro w folded
  have forward : w = (valleyLabels left ++ [Junction.west]) ++
      (valleyLabels down ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++ valleyLabels up ++ [Junction.east] ++
        valleyLabels right) := by simp only [w, List.append_assoc]
  have westCone (xs : List Ray) : .east ∉ valleyLabels xs ++ [Junction.west] := by
    simp [valleyLabels]
    intro r _
    cases r <;> decide
  rcases opening_match_or_accepted_of_valley_after_west_turns first (valleyLabels left ++ [Junction.west])
    (westCone left) down floor up right rightMarked (forward ▸ folded) with accepted | fitDown
  · exact Or.inl (forward.symm ▸ accepted)
  have backward : reverseWord w = (valleyLabels right.reverse ++ [Junction.west]) ++
      (valleyLabels up.reverse ++ [Junction.east] ++ valleyLabels floor.reverse ++ [Junction.west] ++
        valleyLabels down.reverse ++ [Junction.east] ++ valleyLabels left.reverse) := by
    simp only [w, reverseWord_append, reverse_labels, List.append_assoc,
      show reverseWord [.east] = [.west] from rfl, show reverseWord [.west] = [.east] from rfl]
  have foldedBack := (flatFoldable_iff_reverseWord first w).mp folded
  rcases opening_match_or_accepted_of_valley_after_west_turns first (valleyLabels right.reverse ++ [Junction.west])
    (westCone right.reverse) up.reverse floor.reverse down.reverse left.reverse
    (fun empty => leftMarked (List.reverse_eq_nil_iff.mp empty)) (backward ▸ foldedBack) with
    accepted | fitUp
  · rw [← solveWordCached_reverseWord w]
    exact Or.inl (backward.symm ▸ accepted)
  · exact Or.inr ⟨fitDown, by simpa only [List.reverse_reverse] using fitUp⟩

open JunctionInterval in
/-- Compare the two floor projections in the same static fold. A nested
match in either direction gives a checked drawing after attaching the
opening west cone. The inner arms may be ray-free. -/
theorem solveWordCached_complete_of_west_east_west_east (first : Bool)
    (left down floor up right : List Ray) (leftMarked : left ≠ []) (rightMarked : right ≠ []) :
    let w := valleyLabels left ++ [Junction.west] ++ valleyLabels down ++ [Junction.east] ++ valleyLabels floor ++
      [Junction.west] ++ valleyLabels up ++ [Junction.east] ++ valleyLabels right
    FlatFoldable (Assignment.fromJunctions first w.get) → solveWordCached w = true := by
  intro w folded
  obtain ⟨layout⟩ := (flatFoldable_iff_tunnelWallOrder first w.get).mp folded
  let preDown := valleyLabels left ++ [Junction.west]
  let preFloor := preDown ++ valleyLabels down ++ [Junction.east]
  let preUp := preFloor ++ valleyLabels floor ++ [Junction.west]
  let preRight := preUp ++ valleyLabels up ++ [Junction.east]
  obtain ⟨a, aAt, readA⟩ := ray_interval_of_append (w := w) (pre := []) (rays := left)
    (post := [Junction.west] ++ valleyLabels down ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++
      valleyLabels up ++ [Junction.east] ++ valleyLabels right) (by simp only [w, List.nil_append, List.append_assoc])
  obtain ⟨b, bAt, readB⟩ := ray_interval_of_append (w := w) (pre := preDown) (rays := down)
    (post := [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++ valleyLabels up ++ [Junction.east] ++ valleyLabels right)
    (by simp only [w, preDown, List.append_assoc])
  obtain ⟨c, cAt, readC⟩ := ray_interval_of_append (w := w) (pre := preFloor) (rays := floor)
    (post := [Junction.west] ++ valleyLabels up ++ [Junction.east] ++ valleyLabels right)
    (by simp only [w, preFloor, preDown, List.append_assoc])
  obtain ⟨d, dAt, readD⟩ := ray_interval_of_append (w := w) (pre := preUp) (rays := up)
    (post := [Junction.east] ++ valleyLabels right)
    (by simp only [w, preUp, preFloor, preDown, List.append_assoc])
  obtain ⟨f, fAt, readF⟩ := ray_interval_of_append (w := w) (pre := preRight) (rays := right)
    (post := []) (by simp only [w, preRight, preUp, preFloor, preDown, List.append_nil, List.append_assoc])
  obtain ⟨l, lAt, lKind⟩ := turn_at_append (w := w) (pre := valleyLabels left) (turn := .west)
    (post := valleyLabels down ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west] ++
      valleyLabels up ++ [Junction.east] ++ valleyLabels right)
    (by simp only [w, List.append_assoc, List.cons_append, List.nil_append])
  obtain ⟨e, eAt, eKind⟩ := turn_at_append (w := w) (pre := preDown ++ valleyLabels down) (turn := .east)
    (post := valleyLabels floor ++ [Junction.west] ++ valleyLabels up ++ [Junction.east] ++ valleyLabels right)
    (by simp only [w, preDown, List.append_assoc, List.cons_append, List.nil_append])
  obtain ⟨u, uAt, uKind⟩ := turn_at_append (w := w) (pre := preFloor ++ valleyLabels floor) (turn := .west)
    (post := valleyLabels up ++ [Junction.east] ++ valleyLabels right)
    (by simp only [w, preFloor, preDown, List.append_assoc, List.cons_append, List.nil_append])
  obtain ⟨v, vAt, vKind⟩ := turn_at_append (w := w) (pre := preUp ++ valleyLabels up) (turn := .east)
    (post := valleyLabels right) (by
      simp only [w, preUp, preFloor, preDown, List.append_assoc, List.cons_append, List.nil_append])
  have aEnd : a.start + left.length = l.val := by simp [aAt, lAt, valleyLabels]
  have bStart : b.start = l.val + 1 := by simp [bAt, lAt, preDown]
  have bEnd : b.start + down.length = e.val := by simp [bAt, eAt, valleyLabels]
  have cStart : c.start = e.val + 1 := by simp [cAt, eAt, preFloor, Nat.add_assoc]
  have cEnd : c.start + floor.length = u.val := by simp [cAt, uAt, valleyLabels]
  have dStart : d.start = u.val + 1 := by simp [dAt, uAt, preUp, Nat.add_assoc]
  have dEnd : d.start + up.length = v.val := by simp [dAt, vAt, valleyLabels]
  have fStart : f.start = v.val + 1 := by simp [fAt, vAt, preRight, Nat.add_assoc]
  have noEast (xs : List Ray) : .east ∉ valleyLabels xs ++ [Junction.west] := by
    simp [valleyLabels]
    intro r _
    cases r <;> decide
  let rw := fun j : Fin w.length => (w.get j.rev).reverseTurn
  have readRev {xs : List Ray} {i : JunctionInterval w.length xs.length}
      (read : ∀ j, w.get (i.junction j) = (xs.get j).junction) (j : Fin xs.length) :
      rw (i.reversed.junction j) = (xs.reverse.get (j.cast List.length_reverse.symm)).junction := by
    simp only [rw, reversed_junction, Fin.rev_rev, read]
    have tag : xs.reverse.get (j.cast List.length_reverse.symm) = xs.get j.rev := by
      simp only [List.get_eq_getElem, List.getElem_reverse, Fin.val_cast, Fin.val_rev]
      congr 1
      have := j.isLt
      omega
    rw [tag]
    cases xs.get j.rev <;> rfl
  have rWest : rw e.rev = .west := by
    change (w.get e.rev.rev).reverseTurn = .west
    rw [Fin.rev_rev, eKind]
    rfl
  have rEast : rw l.rev = .east := by
    change (w.get l.rev.rev).reverseTurn = .east
    rw [Fin.rev_rev, lKind]
    rfl
  have rcEnd : c.reversed.start + floor.length = e.rev.val := by
    simp only [reversed, Fin.val_rev]
    have := e.isLt
    omega
  have rbStart : b.reversed.start = e.rev.val + 1 := by
    simp only [reversed, Fin.val_rev]
    have := e.isLt
    omega
  have rbEnd : b.reversed.start + down.length = l.rev.val := by
    simp only [reversed, Fin.val_rev]
    have := l.isLt
    omega
  have raStart : a.reversed.start = l.rev.val + 1 := by
    simp only [reversed, Fin.val_rev]
    have := l.isLt
    omega
  let Forward := ∃ pre under beyond, floor = pre ++ (under ++ beyond) ∧
    Arrangable 0 0 right under ∧ Arrangable 0 0 up.reverse (right ++ beyond)
  let Backward := ∃ pre under beyond, floor.reverse = pre ++ (under ++ beyond) ∧
    Arrangable 0 0 left.reverse under ∧ Arrangable 0 0 down.reverse.reverse (left.reverse ++ beyond)
  have rOpening : rw u.rev = .east := by
    change (w.get u.rev.rev).reverseTurn = .east
    rw [Fin.rev_rev, uKind]
    rfl
  have rcStart : c.reversed.start = u.rev.val + 1 := by
    simp only [reversed, Fin.val_rev]
    have := u.isLt
    omega
  have alternatives : Forward ∨ Backward := by
    rcases matches_or_full_projection_of_valley_ascent c d f layout rfl rfl rfl readC readD readF rightMarked
      eKind uKind vKind cStart cEnd dStart dEnd fStart with matched | ⟨route, atEnd, finish⟩
    · exact Or.inl matched
    have leftBackMarked : left.reverse ≠ [] := fun nil => leftMarked (List.reverse_eq_nil_iff.mp nil)
    rcases matches_or_full_projection_of_valley_ascent c.reversed b.reversed a.reversed layout.reverse
      List.length_reverse List.length_reverse List.length_reverse
      (readRev readC) (readRev readB) (readRev readA) leftBackMarked rOpening rWest rEast
      rcStart rcEnd rbStart rbEnd raStart with matched | ⟨routeBack, atBackEnd, finishBack⟩
    · exact Or.inr matched
    have rays {xs : List Ray} {i : JunctionInterval w.length xs.length}
        (read : ∀ j, w.get (i.junction j) = (xs.get j).junction) (j : Fin xs.length) :
        (w.get (i.junction j)).switchWalls = true := by
      rw [read]
      cases xs.get j <;> rfl
    exact resolve_opposite_floor_projections b c d layout (rays readB) (rays readD)
      bEnd cStart cEnd dStart route atEnd finish routeBack atBackEnd finishBack
  rcases alternatives with ⟨pre, under, beyond, read, fitLast, fitAscent⟩ | ⟨pre, under, beyond, read, fitLast, fitAscent⟩
  · have accepted := solveWordCached_of_nested_valley_after_west_turns preDown (noEast left)
      down pre under beyond up right fitLast fitAscent
    simpa only [w, preDown, read, List.append_assoc] using accepted
  · have accepted := solveWordCached_of_nested_valley_after_west_turns (valleyLabels right.reverse ++ [Junction.west])
      (noEast right.reverse) up.reverse pre under beyond down.reverse left.reverse fitLast fitAscent
    rw [← solveWordCached_reverseWord w]
    simpa only [w, reverseWord_append, reverse_labels, read, List.append_assoc,
      show reverseWord [.east] = [.west] from rfl, show reverseWord [.west] = [.east] from rfl] using accepted

end MapFolding.GluingCandidate
