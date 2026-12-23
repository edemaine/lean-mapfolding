import MapFolding.ValleyThirdTurnStatic

/-! Match a terminal descent against a floor block read from its exterior end. -/

namespace MapFolding.TunnelWallOrder

/-- On the turn's page, a ray inside the outer tunnel remains in the
inner tunnel if either end is already there. -/
theorem ray_stays_in_turn_inner {n : Nat} {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder first word) {turn ray : Fin n} (different : turn ≠ ray)
    (page : turn.val % 2 = ray.val % 2) (turnKind : (word turn).switchWalls = false)
    (rayKind : (word ray).switchWalls = true)
    (leftIn : InsideTunnel (wallInterval layout.wallRank ray.castSucc)
      (wallInterval layout.wallRank (turnOuter word turn)))
    (rightIn : InsideTunnel (wallInterval layout.wallRank ray.succ)
      (wallInterval layout.wallRank (turnOuter word turn))) :
    InsideTunnel (wallInterval layout.wallRank ray.castSucc)
        (wallInterval layout.wallRank (turnInner word turn)) ↔
      InsideTunnel (wallInterval layout.wallRank ray.succ)
        (wallInterval layout.wallRank (turnInner word turn)) := by
  rcases TunnelForest.turn_ray_regions layout different page turnKind rayKind with direct | bands
  · exact ⟨fun _ => direct.2.resolve_left (fun outside => outside rightIn),
      fun _ => direct.1.resolve_left (fun outside => outside leftIn)⟩
  · have leftWalls := layout.ordered ray.castSucc
    have rightWalls := layout.ordered ray.succ
    change (wallInterval layout.wallRank ray.castSucc).1 <
      (wallInterval layout.wallRank ray.castSucc).2 at leftWalls
    change (wallInterval layout.wallRank ray.succ).1 <
      (wallInterval layout.wallRank ray.succ).2 at rightWalls
    rcases bands.2.2 with ⟨left,right⟩ | ⟨left,right⟩ <;>
      simp only [BelowTunnel,InsideTunnel] at left right ⊢ <;>
      constructor <;> intro inside <;> omega

end MapFolding.TunnelWallOrder

namespace MapFolding.JunctionInterval

open RayProjection RayMatching TunnelWallOrder

private theorem exists_maximal_projection_inside_west
    {n length middleLength : Nat} {first : Bool} {word : Fin n → Junction}
    (outer : JunctionInterval n length) (middle : JunctionInterval n middleLength)
    (layout : TunnelWallOrder first word) (marked : 0 < length)
    (outerRays : ∀ j : Fin length, (word (outer.junction j)).switchWalls = true)
    (middleRays : ∀ j : Fin middleLength, (word (middle.junction j)).switchWalls = true)
    {west : Fin n} (westKind : word west = .west)
    (outerEnd : outer.start+length = west.val) (after : west.val < middle.start)
    (inside : ∀ p, InsideTunnel (wallInterval layout.wallRank (middle.gap p))
      (wallInterval layout.wallRank west.succ))
    (begins : outer.ContainsGap layout (Fin.last length) (middle.gap 0)) :
    ∃ k, ∃ within : k ≤ middleLength, ∃ route : outer.RayProjection (middle.takePrefix k within) layout,
      route.host 0 = Fin.last length ∧
      (k = middleLength ∨
        ∃ edge : Fin middleLength, edge.val = k ∧ route.host (Fin.last k) = 0 ∧
          (middle.junction edge).val % 2 ≠ (outer.junction ⟨0,marked⟩).val % 2 ∧
          ¬ outer.ContainsGap layout 0 (middle.junction edge).succ) := by
  apply exists_maximal_backward_ray_projection outer middle layout marked outerRays (by omega) begins
  intro k strict route _ atEnd page
  let cut := middle.junction ⟨k,strict⟩
  have westNotEast : Junction.west ≠ .east := by decide
  have turn : (word west).switchWalls = false := by rw [westKind]; rfl
  have westBefore : west.val < cut.val := by
    change west.val < middle.start+k
    omega
  have bands := layout.ray_stays_in_turn_inner (Fin.ne_of_lt westBefore) (outerEnd ▸ page) turn
    (middleRays ⟨k,strict⟩)
    (by simpa only [turnOuter,westKind,westNotEast,ite_false,middle.gap_castSucc] using inside (Fin.castSucc ⟨k,strict⟩))
    (by simpa only [turnOuter,westKind,westNotEast,ite_false,middle.gap_succ] using inside (Fin.succ ⟨k,strict⟩))
  have hostGap : outer.gap (Fin.last length) = west.castSucc := Fin.ext outerEnd
  have held : outer.ContainsGap layout (Fin.last length) cut.castSucc :=
    atEnd ▸ route.contains (Fin.last k)
  have nested : InsideTunnel (wallInterval layout.wallRank cut.castSucc)
      (wallInterval layout.wallRank (turnInner word west)) := by
    simpa only [ContainsGap,hostGap,turnInner,westKind,westNotEast,ite_false] using held
  simpa only [ContainsGap,hostGap,turnInner,westKind,westNotEast,ite_false] using bands.mp nested


/-- If the next ray leaves the enclosing tunnel, it leaves through the
free side of the first host of a backward projection. -/
private theorem RayProjection.finishes_at_first_host_before_exiting
    {n aLength bLength : Nat} {first : Bool} {word : Fin n → Junction}
    {outer : JunctionInterval n aLength} {middle : JunctionInterval n bLength}
    {layout : TunnelWallOrder first word} (route : outer.RayProjection middle layout)
    (marked : 0 < aLength) (rays : ∀ j, (word (outer.junction j)).switchWalls = true)
    {roof : Fin (n+1)} (under : ∀ p, InsideTunnel (wallInterval layout.wallRank (outer.gap p))
      (wallInterval layout.wallRank roof))
    {edge : Fin n} (edgeAt : edge.val = middle.start+bLength)
    (apart : ∀ j, outer.junction j ≠ edge)
    (page : edge.val % 2 = (outer.junction ⟨aLength-1,by omega⟩).val % 2)
    (outside : ¬ InsideTunnel (wallInterval layout.wallRank edge.succ)
      (wallInterval layout.wallRank roof)) :
    route.host (Fin.last bLength) = 0 ∧ edge.val % 2 ≠ (outer.junction ⟨0,marked⟩).val % 2 := by
  let host := route.host (Fin.last bLength)
  have atEdge : middle.gap (Fin.last bLength) = edge.castSucc := Fin.ext edgeAt.symm
  have held : outer.ContainsGap layout host edge.castSucc := atEdge ▸ route.contains (Fin.last bLength)
  have noNeighbor : ¬ ∃ other, outer.AdjacentOnSide (edge.val % 2) host other := by
    rintro ⟨other,adjacent⟩
    rcases outer.follows_ray_on_side layout rays edge apart host other adjacent false held
        with same | moved
    · exact outside ⟨(under host).1.trans same.1, same.2.trans (under host).2⟩
    · exact outside ⟨(under other).1.trans moved.1, moved.2.trans (under other).2⟩
  have initial : host = 0 := by
    by_contra nonzero
    by_cases atLast : host = Fin.last aLength
    · let last : Fin aLength := ⟨aLength-1,by omega⟩
      exact noNeighbor ⟨last.castSucc,last,page.symm,Or.inr
        ⟨atLast.trans (Fin.ext (by change aLength = aLength-1+1; omega)),rfl⟩⟩
    · exact noNeighbor (outer.exists_adjacent_on_side_of_interior (Nat.mod_lt _ (by decide))
        (Nat.pos_of_ne_zero (fun h => nonzero (Fin.ext h))) (Fin.lt_last_iff_ne_last.mpr atLast))
  refine ⟨initial,?_⟩
  intro same
  let entry : Fin aLength := ⟨0,marked⟩
  exact noNeighbor ⟨entry.succ,entry,same.symm,Or.inl ⟨initial,rfl⟩⟩

/-- Read the positions, labels, and signed balances of a backward
projection through a prefix of the moving ray run. -/
theorem RayProjection.backward_prefix_match
    {n : Nat} {first : Bool} {word : Fin n → Junction} {outerRays middleRays : List Ray}
    {outer : JunctionInterval n outerRays.length} {middle : JunctionInterval n middleRays.length}
    {layout : TunnelWallOrder first word} {k : Nat} {within : k ≤ middleRays.length}
    (route : outer.RayProjection (middle.takePrefix k within) layout)
    (outerReads : ∀ j, word (outer.junction j) = (outerRays.get j).junction)
    (middleReads : ∀ j, word (middle.junction j) = (middleRays.get j).junction)
    (side : middle.start % 2 = (outer.start+outerRays.length+1) % 2)
    (phase : tunnelPhase first word (middle.gap 0) =
      tunnelPhase first word (outer.gap (Fin.last outerRays.length)))
    (start : route.host 0 = Fin.last outerRays.length) (finish : route.host (Fin.last k) = 0)
    (exposed : route.StartWallExposedAt (Fin.last outerRays.length)) :
    ∃ matching : Fin outerRays.reverse.length ↪o Fin middleRays.length,
      (∀ i, matching i = (route.firstCrossing start finish (i.cast List.length_reverse).rev).cut.castLE within) ∧
      (∀ i, outerRays.reverse.get i = middleRays.get (matching i)) ∧
      (∀ i, balance (outerRays.reverse.take i.val) = balance (middleRays.take (matching i).val)) := by
  let taken := middleRays.take k
  have len : k = taken.length := (List.length_take_of_le within).symm
  generalize prefixEq : taken = kept
  rw [prefixEq] at len
  have keptEq : kept = middleRays.take k := prefixEq.symm
  subst k
  let clipped := middle.takePrefix kept.length within
  have sameIndex {xs ys : List Ray} (same : xs = ys) (i : Nat) (hx : i < xs.length)
      (hy : i < ys.length) : xs[i] = ys[i] := by
    subst ys
    rfl
  have takenRead (i : Nat) (hi : i < kept.length) :
      kept[i] = middleRays[i]'(hi.trans_le within) := by
    have inTake : i < (middleRays.take kept.length).length := keptEq ▸ hi
    exact (sameIndex keptEq i hi inTake).trans List.getElem_take
  have clippedReads (j : Fin kept.length) : word (clipped.junction j) = (kept.get j).junction := by
    rw [show clipped.junction j = middle.junction (j.castLE within) from rfl, middleReads]
    exact congrArg Ray.junction (takenRead j.val j.isLt).symm
  obtain ⟨matching,atCut,reads,levels⟩ := backward_projection_match outer clipped layout
    outerReads clippedReads side phase route start finish exposed
  let placement : Fin outerRays.reverse.length ↪o Fin middleRays.length :=
    OrderEmbedding.ofStrictMono (fun j => (matching j).castLE within) (fun _ _ lt => matching.strictMono lt)
  have labels (j : Fin outerRays.reverse.length) : outerRays.reverse.get j = middleRays.get (placement j) := by
    exact (reads j).trans (takenRead (matching j).val (matching j).isLt)
  have balances (j : Fin outerRays.reverse.length) :
      balance (outerRays.reverse.take j.val) = balance (middleRays.take (placement j).val) := by
    refine (levels j).trans ((congrArg (fun rs => balance (rs.take (matching j).val)) keptEq).trans ?_)
    rw [List.take_take, min_eq_left (matching j).isLt.le]
    rfl
  exact ⟨placement,fun i => congrArg (Fin.castLE within) (atCut i),labels,balances⟩

/-- Read a projected ray prefix, starting against an exterior wall and
reaching the first host, as a match in the full moving run. -/
private theorem RayProjection.arrangable_of_backward_prefix_with_entry
    {n : Nat} {first : Bool} {word : Fin n → Junction} {outerRays middleRays : List Ray}
    {outer : JunctionInterval n outerRays.length} {middle : JunctionInterval n middleRays.length}
    {layout : TunnelWallOrder first word} {k : Nat} {within : k ≤ middleRays.length}
    (route : outer.RayProjection (middle.takePrefix k within) layout)
    (outerReads : ∀ j, word (outer.junction j) = (outerRays.get j).junction)
    (middleReads : ∀ j, word (middle.junction j) = (middleRays.get j).junction)
    (side : middle.start % 2 = (outer.start+outerRays.length+1) % 2)
    (phase : tunnelPhase first word (middle.gap 0) =
      tunnelPhase first word (outer.gap (Fin.last outerRays.length)))
    (start : route.host 0 = Fin.last outerRays.length) (finish : route.host (Fin.last k) = 0)
    {entry : Fin n} (entryAt : middle.start = entry.val+1) (roof : Fin (n+1))
    (under : ∀ p, InsideTunnel (wallInterval layout.wallRank (middle.gap p))
      (wallInterval layout.wallRank roof))
    (outside : (layout.wallRank ((word entry).switchWalls,entry.castSucc)).val <
        (wallInterval layout.wallRank roof).1 ∨
      (wallInterval layout.wallRank roof).2 <
        (layout.wallRank ((word entry).switchWalls,entry.castSucc)).val) :
    Arrangable 0 (balance middleRays - balance outerRays) outerRays.reverse middleRays := by
  have exposed : route.StartWallExposedAt (Fin.last outerRays.length) := by
    intro j odd _ _ b
    apply start_wall_clear_of_external_entry (middle.takePrefix k within) layout entryAt roof j odd _ _ outside b
    · exact under (j.castSucc.castLE (Nat.succ_le_succ within))
    · exact under (j.succ.castLE (Nat.succ_le_succ within))
  obtain ⟨placement,_,labels,balances⟩ := route.backward_prefix_match
    outerReads middleReads side phase start finish exposed
  simpa only [balance_reverse,sub_eq_add_neg] using arrangable_of_equal_prefix_balances placement labels balances

private theorem arrangable_of_enclosed_run_between_exterior_cut_and_entry
    {n : Nat} {first : Bool} {word : Fin n → Junction} {outerRays middleRays : List Ray}
    (outer : JunctionInterval n outerRays.length) (middle : JunctionInterval n middleRays.length)
    (layout : TunnelWallOrder first word)
    (outerReads : ∀ j, word (outer.junction j) = (outerRays.get j).junction)
    (middleReads : ∀ j, word (middle.junction j) = (middleRays.get j).junction)
    (marked : 0 < outerRays.length)
    {west entry edge : Fin n} (westKind : word west = .west)
    (outerEnd : outer.start + outerRays.length = west.val) (after : west.val < middle.start)
    (entryAt : middle.start = entry.val+1) (edgeAt : edge.val = middle.start+middleRays.length)
    (side : middle.start % 2 = (outer.start+outerRays.length+1) % 2)
    (edgeSide : edge.val % 2 = (outer.junction ⟨outerRays.length-1,by omega⟩).val % 2)
    (phase : tunnelPhase first word (middle.gap 0) =
      tunnelPhase first word (outer.gap (Fin.last outerRays.length)))
    (outerInside : ∀ p, InsideTunnel (wallInterval layout.wallRank (outer.gap p))
      (wallInterval layout.wallRank west.succ))
    (middleInside : ∀ p, InsideTunnel (wallInterval layout.wallRank (middle.gap p))
      (wallInterval layout.wallRank west.succ))
    (begins : outer.ContainsGap layout (Fin.last outerRays.length) (middle.gap 0))
    (entryWall : (layout.wallRank ((word entry).switchWalls,entry.castSucc)).val <
        (wallInterval layout.wallRank west.succ).1 ∨
      (wallInterval layout.wallRank west.succ).2 <
        (layout.wallRank ((word entry).switchWalls,entry.castSucc)).val)
    (edgeOutside : ¬ InsideTunnel (wallInterval layout.wallRank edge.succ)
      (wallInterval layout.wallRank west.succ)) :
    Arrangable 0 (balance middleRays - balance outerRays) outerRays.reverse middleRays := by
  have aRays (j : Fin outerRays.length) : (word (outer.junction j)).switchWalls = true := by
    rw [outerReads]
    cases outerRays.get j <;> rfl
  have bRays (j : Fin middleRays.length) : (word (middle.junction j)).switchWalls = true := by
    rw [middleReads]
    cases middleRays.get j <;> rfl
  obtain ⟨k,within,route,start,stops⟩ := exists_maximal_projection_inside_west outer middle layout marked
    aRays bRays westKind outerEnd after middleInside begins
  have finish : route.host (Fin.last k) = 0 := by
    rcases stops with complete | ⟨_,_,atFirst,_,_⟩
    · subst k
      let full : outer.RayProjection middle layout := route
      have distinct (j : Fin outerRays.length) : outer.junction j ≠ edge := by
        intro eq
        have positions := congrArg Fin.val eq
        change outer.start+j.val = edge.val at positions
        have := j.isLt
        omega
      exact (full.finishes_at_first_host_before_exiting marked aRays outerInside edgeAt distinct
        edgeSide edgeOutside).1
    · exact atFirst
  exact route.arrangable_of_backward_prefix_with_entry outerReads middleReads side phase start finish
    entryAt west.succ middleInside entryWall

def reverseRayRun {n : Nat} (rays : List Ray) (run : JunctionInterval n rays.length) :
    JunctionInterval n rays.reverse.length :=
  ⟨run.reversed.start, by simpa only [List.length_reverse] using run.reversed.fits⟩

theorem reverseRayRun_gap {n : Nat} (rays : List Ray) (run : JunctionInterval n rays.length)
    (p : Fin (rays.reverse.length+1)) :
    (reverseRayRun rays run).gap p =
      (run.gap (p.cast (congrArg (· + 1) List.length_reverse)).rev).rev := by
  rw [← reversed_gap]
  rfl

theorem reverseRayRun_junction {n : Nat} (rays : List Ray) (run : JunctionInterval n rays.length)
    (p : Fin rays.reverse.length) :
    (reverseRayRun rays run).junction p = (run.junction (p.cast List.length_reverse).rev).rev := by
  rw [← reversed_junction]
  rfl

theorem reverseRayRun_read {n : Nat} {word : Fin n → Junction}
    (rays : List Ray) (run : JunctionInterval n rays.length)
    (reads : ∀ j, word (run.junction j) = (rays.get j).junction)
    (j : Fin rays.reverse.length) :
    (word ((reverseRayRun rays run).junction j).rev).reverseTurn = (rays.reverse.get j).junction := by
  rw [reverseRayRun_junction, Fin.rev_rev, reads]
  have aligned : rays.get (j.cast List.length_reverse).rev = rays.reverse.get j := by
    simp only [List.get_eq_getElem,List.getElem_reverse,Fin.val_rev,Fin.val_cast,Nat.sub_sub,
      Nat.add_comm 1]
  rw [aligned]
  cases rays.reverse.get j <;> rfl

/-- The terminal run matches against the reversed floor between its
entrance and exterior end when both runs stay in the last host. -/
theorem terminal_run_matches_reversed_floor_block
    {n : Nat} {first : Bool} {word : Fin n → Junction} {ending floorRays : List Ray}
    (terminal : JunctionInterval n ending.length) (floor : JunctionInterval n floorRays.length)
    (layout : TunnelWallOrder first word)
    (terminalReads : ∀ j, word (terminal.junction j) = (ending.get j).junction)
    (floorReads : ∀ j, word (floor.junction j) = (floorRays.get j).junction)
    (marked : 0 < ending.length)
    {east entry exit : Fin n} (eastKind : word east = .east)
    (terminalStart : terminal.start = east.val+1) (beforeEast : floor.start+floorRays.length < east.val)
    (entryAt : floor.start = entry.val+1) (exitAt : exit.val = floor.start+floorRays.length)
    (exitSide : exit.val % 2 = east.val % 2) (entrySide : entry.val % 2 = terminal.start % 2)
    (phase : tunnelPhase first word (floor.gap (Fin.last floorRays.length)) =
      tunnelPhase first word (terminal.gap 0))
    (terminalInside : ∀ p, InsideTunnel (wallInterval layout.wallRank (terminal.gap p))
      (wallInterval layout.wallRank east.castSucc))
    (floorInside : ∀ p, InsideTunnel (wallInterval layout.wallRank (floor.gap p))
      (wallInterval layout.wallRank east.castSucc))
    (finishes : terminal.ContainsGap layout 0 (floor.gap (Fin.last floorRays.length)))
    (exitWall : ∀ a, (layout.wallRank (a,exit.succ)).val < (wallInterval layout.wallRank east.castSucc).1 ∨
      (wallInterval layout.wallRank east.castSucc).2 < (layout.wallRank (a,exit.succ)).val)
    (entryOutside : ¬ InsideTunnel (wallInterval layout.wallRank entry.castSucc)
      (wallInterval layout.wallRank east.castSucc)) :
    Arrangable 0 (balance floorRays - balance ending) ending floorRays.reverse := by
  let outer := reverseRayRun ending terminal
  let middle := reverseRayRun floorRays floor
  have outerStart : outer.start = n-(terminal.start+ending.length) := rfl
  have middleStart : middle.start = n-(floor.start+floorRays.length) := rfl
  have fitTerminal := terminal.fits
  have fitFloor := floor.fits
  have eastBound := east.isLt
  have entryBound := entry.isLt
  have exitBound := exit.isLt
  have endAt : outer.start+ending.reverse.length = east.rev.val := by
    simp only [outerStart,List.length_reverse,Fin.val_rev]
    omega
  have after : east.rev.val < middle.start := by simp only [middleStart,Fin.val_rev]; omega
  have atStart : middle.start = exit.rev.val+1 := by simp only [middleStart,Fin.val_rev]; omega
  have atEdge : entry.rev.val = middle.start+floorRays.reverse.length := by
    simp only [middleStart,List.length_reverse,Fin.val_rev]
    omega
  have side : middle.start%2 = (outer.start+ending.reverse.length+1)%2 := by
    rw [endAt]
    simp only [middleStart,Fin.val_rev]
    omega
  have edgeSide : entry.rev.val%2 = (outer.junction ⟨ending.reverse.length-1,by simpa using marked⟩).val%2 := by
    change entry.rev.val%2 = (outer.start+(ending.reverse.length-1))%2
    simp only [outerStart,List.length_reverse,Fin.val_rev]
    omega
  have outerFirst : ((outer.gap (Fin.last ending.reverse.length)).rev) = terminal.gap 0 := by
    simp only [outer,reverseRayRun_gap,Fin.rev_rev]
    congr 1
    apply Fin.ext
    simp
  have middleFirst : ((middle.gap 0).rev) = floor.gap (Fin.last floorRays.length) := by
    simp only [middle,reverseRayRun_gap,Fin.rev_rev]
    congr 1
  have revPhase : tunnelPhase (tunnelPhase first word (Fin.last n)) (fun j => (word j.rev).reverseTurn)
      (middle.gap 0) = tunnelPhase (tunnelPhase first word (Fin.last n)) (fun j => (word j.rev).reverseTurn)
      (outer.gap (Fin.last ending.reverse.length)) := by
    rw [phase_reverse,phase_reverse,middleFirst,outerFirst]
    exact phase
  have west : (word east.rev.rev).reverseTurn = .west := by rw [Fin.rev_rev,eastKind]; rfl
  have outerUnder (p : Fin (ending.reverse.length+1)) :
      InsideTunnel (wallInterval layout.reverse.wallRank (outer.gap p))
        (wallInterval layout.reverse.wallRank east.rev.succ) := by
    change InsideTunnel (wallInterval layout.wallRank (outer.gap p).rev)
      (wallInterval layout.wallRank east.rev.succ.rev)
    rw [show outer.gap p = _ from reverseRayRun_gap ending terminal p, Fin.rev_rev,
      Fin.rev_succ,Fin.rev_rev]
    exact terminalInside _
  have middleUnder (p : Fin (floorRays.reverse.length+1)) :
      InsideTunnel (wallInterval layout.reverse.wallRank (middle.gap p))
        (wallInterval layout.reverse.wallRank east.rev.succ) := by
    change InsideTunnel (wallInterval layout.wallRank (middle.gap p).rev)
      (wallInterval layout.wallRank east.rev.succ.rev)
    rw [show middle.gap p = _ from reverseRayRun_gap floorRays floor p, Fin.rev_rev,
      Fin.rev_succ,Fin.rev_rev]
    exact floorInside _
  have startHeld : outer.ContainsGap layout.reverse (Fin.last ending.reverse.length) (middle.gap 0) := by
    change InsideTunnel (wallInterval layout.wallRank (middle.gap 0).rev)
      (wallInterval layout.wallRank (outer.gap (Fin.last ending.reverse.length)).rev)
    rwa [middleFirst,outerFirst]
  have revOutside : ¬ InsideTunnel (wallInterval layout.reverse.wallRank entry.rev.succ)
      (wallInterval layout.reverse.wallRank east.rev.succ) := by
    change ¬ InsideTunnel (wallInterval layout.wallRank entry.rev.succ.rev)
      (wallInterval layout.wallRank east.rev.succ.rev)
    simpa only [Fin.rev_succ,Fin.rev_rev] using entryOutside
  have wall (a : Bool) : (layout.reverse.wallRank (a,exit.rev.castSucc)).val <
      (wallInterval layout.reverse.wallRank east.rev.succ).1 ∨
        (wallInterval layout.reverse.wallRank east.rev.succ).2 <
          (layout.reverse.wallRank (a,exit.rev.castSucc)).val := by
    simpa only [TunnelWallOrder.reverse,wallInterval,Fin.rev_castSucc,Fin.rev_succ,Fin.rev_rev]
      using exitWall a
  simpa only [List.reverse_reverse,balance_reverse] using
    arrangable_of_enclosed_run_between_exterior_cut_and_entry outer middle layout.reverse
      (reverseRayRun_read ending terminal terminalReads) (reverseRayRun_read floorRays floor floorReads)
      (by simpa using marked) west endAt after atStart atEdge side edgeSide revPhase
      outerUnder middleUnder startHeld (wall _) revOutside

end MapFolding.JunctionInterval
