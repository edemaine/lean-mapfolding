import MapFolding.ValleyThirdTurnStatic
import MapFolding.ValleyThirdTurn
import MapFolding.AnchoredValleySplice

namespace MapFolding.GluingCandidate

open List RayDiagram RayMatching StackAssembly

private theorem reverse_labels (labels : List Ray) :
    reverseWord (valleyLabels labels) = valleyLabels labels.reverse := by
  unfold reverseWord valleyLabels
  rw [← List.map_reverse, List.map_map]
  apply List.map_congr_left
  intro ray _
  cases ray <;> rfl

private theorem adjacent_on_start_page_of_odd_run {n length : Nat}
    (interval : JunctionInterval n length) (odd : length % 2 = 1) (p : Fin (length + 1)) :
    ∃ q, interval.AdjacentOnSide (interval.start % 2) p q := by
  by_cases initial : p = 0
  · subst p
    let firstRay : Fin length := ⟨0, by omega⟩
    refine ⟨firstRay.succ, firstRay, by simp [JunctionInterval.junction, firstRay], Or.inl ⟨?_, rfl⟩⟩
    exact Fin.ext rfl
  by_cases final : p = Fin.last length
  · let lastRay : Fin length := ⟨length - 1, by omega⟩
    refine ⟨lastRay.castSucc, lastRay, ?_, Or.inr ⟨?_, rfl⟩⟩
    · change (interval.start + (length - 1)) % 2 = interval.start % 2
      omega
    · exact final.trans (Fin.ext (by simp only [Fin.val_succ, lastRay, Fin.val_last]; omega))
  · have before : p.val < length := by
      have le := Fin.le_last p
      exact lt_of_le_of_ne le (fun eq => final (Fin.ext eq))
    have after : 0 < p.val := Nat.pos_of_ne_zero fun eq => initial (Fin.ext eq)
    exact interval.exists_adjacent_on_side_of_interior (Nat.mod_lt _ (by decide)) after before

/-- A nested projection determines the opening tunnel if the later
descent is longer, or if the ascent has an incident ray on the opening
turn's page at either endpoint. -/
def AlternatingValleyOpeningCondition (middle ascent right : List Ray) : Prop :=
  middle.length < right.length ∨ (middle.length % 2 = 0 ∧ ascent.length % 2 = 1)

private theorem alternating_four_turn_matches_of_nested_projection (first : Bool)
    (left middle ascent right finish : List Ray)
    (openingMarked : left ≠ []) (middleMarked : middle ≠ []) (ascentMarked : ascent ≠ [])
    (openingCondition : AlternatingValleyOpeningCondition middle ascent right)
    (noFar : ¬ ∃ net, Arrangable 0 net finish right.reverse) :
    let triple := valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west] ++
      valleyLabels ascent ++ [.east] ++ valleyLabels right
    let w := triple ++ ([.west] ++ valleyLabels finish)
    FlatFoldable (Assignment.fromJunctions first w.get) →
      EastWestEastMatches left middle ascent right := by
  intro triple w folded
  obtain ⟨layout⟩ := (flatFoldable_iff_tunnelWallOrder first w.get).mp folded
  obtain ⟨forward⟩ := three_turn_ray_positions (w := w) (trailing := [.west] ++ valleyLabels finish)
    left middle ascent right (by simp only [w, triple, List.append_assoc])
  let v := reverseWord w
  obtain ⟨backLayout, ranks⟩ := exists_reverseWord_with_ranks layout (v := v) rfl
  let arms := valleyLabels finish.reverse ++ [.east] ++ valleyLabels right.reverse ++ [.west] ++
    valleyLabels ascent.reverse ++ [.east] ++ valleyLabels middle.reverse
  have backRead : v = arms ++ ([.west] ++ valleyLabels left.reverse) := by
    simp only [v, w, triple, arms, reverseWord_append, reverse_labels,
      show reverseWord [.west] = [.east] from rfl, show reverseWord [.east] = [.west] from rfl,
      List.append_assoc]
  obtain ⟨back⟩ := three_turn_ray_positions (w := v) (trailing := [.west] ++ valleyLabels left.reverse)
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
    (w := v) (pre := arms ++ [.west]) (rays := left.reverse) (post := [])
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
    have inside : forward.c.ContainsGap layout (route.host 0) forward.e.castSucc := by
      rcases openingCondition with long | ⟨even, odd⟩
      · exact JunctionInterval.ascent_hosts_opening_east_of_long_descent
          forward.b forward.c forward.d layout (List.length_pos_of_ne_nil ascentMarked) long
          (rays forward.readB) (rays forward.readC) (rays forward.readD)
          forward.eKind forward.uKind forward.vKind forward.bBeg forward.bEnd forward.cBeg
          forward.cEnd forward.dBeg route ends
      · have side : forward.c.start % 2 = forward.e.val % 2 := by
          have := forward.bBeg
          have := forward.bEnd
          have := forward.cBeg
          omega
        have different (j : Fin ascent.length) : forward.c.junction j ≠ forward.e := by
          intro same
          have index := congrArg Fin.val same
          change forward.c.start + j.val = forward.e.val at index
          have := forward.bBeg
          have := forward.bEnd
          have := forward.cBeg
          omega
        have adjacent := adjacent_on_start_page_of_odd_run forward.c odd (route.host 0)
        rw [side] at adjacent
        exact route.hosts_east_outer_of_incidence (rays forward.readC) forward.eKind
          forward.bBeg different adjacent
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
  (valleyLabels left ++ [.east] ++ valleyLabels middle ++ [.west] ++
    valleyLabels ascent ++ [.east] ++ valleyLabels right) ++ ([.west] ++ valleyLabels finish)

private theorem ray_labels_no_east {rays : List Ray} : Junction.east ∉ valleyLabels rays := by
  intro mem
  obtain ⟨ray, _, eq⟩ := List.mem_map.mp mem
  cases ray <;> cases eq

private theorem solveWordCached_complete_of_nested_alternating_four_turns (first : Bool)
    (left middle ascent right finish : List Ray)
    (openingMarked : left ≠ []) (middleMarked : middle ≠ []) (ascentMarked : ascent ≠ [])
    (openingCondition : AlternatingValleyOpeningCondition middle ascent right)
    (noFar : ¬ ∃ net, Arrangable 0 net finish right.reverse)
    (folded : FlatFoldable
      (Assignment.fromJunctions first (alternatingFourTurnWord left middle ascent right finish).get)) :
    solveWordCached (alternatingFourTurnWord left middle ascent right finish) = true := by
  have fits := alternating_four_turn_matches_of_nested_projection first left middle ascent right finish
    openingMarked middleMarked ascentMarked openingCondition noFar folded
  obtain ⟨before, last, valid, read, outside⟩ :=
    (east_west_east_extreme_finish_iff_matches left middle ascent right openingMarked).mpr fits
  have noEast : Junction.east ∉ [.west] ++ valleyLabels finish := by
    simp [ray_labels_no_east]
  obtain ⟨pre, final, checked, spelling, _⟩ :=
    check_append_no_east_of_extreme_finish valid outside ([.west] ++ valleyLabels finish) noEast
  exact (AcceptedGap.solveWordCached_iff_diagram _).mpr
    ⟨pre ++ [final], by simpa only [alternatingFourTurnWord, read] using spelling, checked⟩

/-- The alternating four-turn word is complete if an unmatched outer
arm forces the needed opening containment in the other traversal.
In particular, both descents may have any positive even lengths and
the middle ascent any odd length. -/
theorem solveWordCached_complete_of_alternating_four_turns (first : Bool)
    (left middle ascent right finish : List Ray)
    (openingMarked : left ≠ []) (middleMarked : middle ≠ []) (ascentMarked : ascent ≠ [])
    (rightMarked : right ≠ []) (finishMarked : finish ≠ [])
    (fromLeft : (∃ net, Arrangable 0 net left.reverse middle) ∨
      AlternatingValleyOpeningCondition right ascent middle)
    (fromRight : (∃ net, Arrangable 0 net finish right.reverse) ∨
      AlternatingValleyOpeningCondition middle ascent right)
    (folded : FlatFoldable
      (Assignment.fromJunctions first (alternatingFourTurnWord left middle ascent right finish).get)) :
    solveWordCached (alternatingFourTurnWord left middle ascent right finish) = true := by
  let w := alternatingFourTurnWord left middle ascent right finish
  by_cases far : ∃ net, Arrangable 0 net finish right.reverse
  · by_cases near : ∃ net, Arrangable 0 net left.reverse middle
    · obtain ⟨leftNet, leftFit⟩ := near
      obtain ⟨rightNet, rightFit⟩ := far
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
    · have back : reverseWord w =
          alternatingFourTurnWord finish.reverse right.reverse ascent.reverse middle.reverse left.reverse := by
        simp only [w, alternatingFourTurnWord, reverseWord_append, reverse_labels,
          show reverseWord [.east] = [.west] from rfl, show reverseWord [.west] = [.east] from rfl,
          List.append_assoc]
      have foldedBack : FlatFoldable (Assignment.fromJunctions first (reverseWord w).get) :=
        (flatFoldable_iff_reverseWord first w).mp folded
      have condition := fromLeft.resolve_left near
      have accepted := solveWordCached_complete_of_nested_alternating_four_turns first
        finish.reverse right.reverse ascent.reverse middle.reverse left.reverse
        (by simpa using finishMarked)
        (by simpa using rightMarked)
        (by simpa using ascentMarked)
        (by simpa only [AlternatingValleyOpeningCondition, List.length_reverse] using condition)
        (by simpa only [List.reverse_reverse] using near) (back ▸ foldedBack)
      exact (solveWordCached_reverseWord w).symm ▸ (back.symm ▸ accepted)
  · exact solveWordCached_complete_of_nested_alternating_four_turns first left middle ascent right finish
      openingMarked middleMarked ascentMarked (fromRight.resolve_left far) far folded

/-- The alternating four-turn family where each end either fits
its floor or permits the nested construction in the opposite direction. -/
def AlternatingFourTurnValley (w : List Junction) : Prop :=
  ∃ left middle ascent right finish : List Ray,
    left ≠ [] ∧ middle ≠ [] ∧ ascent ≠ [] ∧ right ≠ [] ∧ finish ≠ [] ∧
    ((∃ net, Arrangable 0 net left.reverse middle) ∨ AlternatingValleyOpeningCondition right ascent middle) ∧
    ((∃ net, Arrangable 0 net finish right.reverse) ∨ AlternatingValleyOpeningCondition middle ascent right) ∧
    w = alternatingFourTurnWord left middle ascent right finish

theorem AlternatingFourTurnValley.complete {w : List Junction} (shape : AlternatingFourTurnValley w)
    (first : Bool) (folded : FlatFoldable (Assignment.fromJunctions first w.get)) :
    solveWordCached w = true := by
  obtain ⟨left, middle, ascent, right, finish, openingMarked, middleMarked, ascentMarked, rightMarked,
    finishMarked, fromLeft, fromRight, rfl⟩ := shape
  exact solveWordCached_complete_of_alternating_four_turns first left middle ascent right finish
    openingMarked middleMarked ascentMarked rightMarked finishMarked fromLeft fromRight folded

end MapFolding.GluingCandidate
