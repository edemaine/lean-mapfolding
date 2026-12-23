import MapFolding.OpeningTailMatch
import MapFolding.TerminalDescentProjection

/-! Read the matched terminal prefix of an opening projection. -/

namespace MapFolding.JunctionInterval

open RayMatching RayProjection

/-- A backward projection ending at its smallest visited host gives an
adjusted match in the suffix starting at that host. -/
theorem RayProjection.adjusted_match_of_exposed_start_on_suffix
    {n size : Nat} {first : Bool} {word : Fin n → Junction} {outerRays : List Ray}
    {outer : JunctionInterval n outerRays.length} {middle : JunctionInterval n size}
    {layout : TunnelWallOrder first word} (route : outer.RayProjection middle layout)
    (reads : ∀ j, word (outer.junction j) = (outerRays.get j).junction)
    (page : middle.start%2 = (outer.start+outerRays.length+1)%2)
    (phase : tunnelPhase first word (middle.gap 0) =
      tunnelPhase first word (outer.gap (Fin.last outerRays.length)))
    (start : route.host 0 = Fin.last outerRays.length)
    (exposed : route.StartWallExposedAt (Fin.last outerRays.length))
    {k : Nat} (finish : (route.host (Fin.last size)).val = k)
    (least : ∀ p, k ≤ (route.host p).val) :
    ∃ within : (outerRays.drop k).length ≤ outerRays.length,
      let suffix := outer.takeSuffix (outerRays.drop k).length within
      (∀ j, word (suffix.junction j) = ((outerRays.drop k).get j).junction) ∧
        AdjustedRayMatch suffix middle first word := by
  let rays := outerRays.drop k
  have fits : k ≤ outerRays.length := (least 0).trans (by rw [start,Fin.val_last])
  have len : rays.length = outerRays.length-k := List.length_drop
  have within : rays.length ≤ outerRays.length := by omega
  have offset : outerRays.length-rays.length = k := by omega
  let suffix := outer.takeSuffix rays.length within
  have after : suffix.start+rays.length = outer.start+outerRays.length := by
    change outer.start+(outerRays.length-rays.length)+rays.length = _
    omega
  have readSuffix (j : Fin rays.length) : word (suffix.junction j) = (rays.get j).junction := by
    let i : Fin outerRays.length := ⟨k+j.val,by have := j.isLt; omega⟩
    have same : suffix.junction j = outer.junction i := Fin.ext (by
      change outer.start+(outerRays.length-rays.length)+j.val = outer.start+(k+j.val)
      rw [offset,Nat.add_assoc])
    rw [same,reads]
    simp only [rays,i,List.get_eq_getElem,List.getElem_drop]
  let projected := route.restrictHostSuffix rays.length within (by simpa only [offset] using least)
  have startProjected : projected.host 0 = Fin.last rays.length := Fin.ext (by
    change (route.host 0).val-(outerRays.length-rays.length) = rays.length
    rw [start,Fin.val_last,offset,len])
  have finishProjected : projected.host (Fin.last size) = 0 := Fin.ext (by
    change (route.host (Fin.last size)).val-(outerRays.length-rays.length) = 0
    rw [finish,offset,Nat.sub_self])
  have exposedProjected : projected.StartWallExposedAt (Fin.last rays.length) := by
    intro j side left right
    have oldLast (p : Fin (size+1)) (atLast : projected.host p = Fin.last rays.length) :
        route.host p = Fin.last outerRays.length := by
      apply Fin.ext
      have lower := least p
      have index := congrArg Fin.val atLast
      change (route.host p).val-(outerRays.length-rays.length) = rays.length at index
      rw [offset,len] at index
      simp only [Fin.val_last]
      omega
    exact exposed j side (oldLast _ left) (oldLast _ right)
  have lastGap : suffix.gap (Fin.last rays.length) = outer.gap (Fin.last outerRays.length) :=
    Fin.ext after
  have allRays (j : Fin rays.length) : (word (suffix.junction j)).switchWalls = true := by
    rw [readSuffix]
    cases rays.get j <;> rfl
  exact ⟨within,readSuffix,projected.adjusted_match_of_exposed_start allRays
    (by rw [after]; exact page) (lastGap ▸ phase) startProjected finishProjected exposedProjected⟩

end MapFolding.JunctionInterval

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching RayProjection

/-- Split the visited terminal prefix at the opening turn. The remaining
terminal rays lie beyond the smallest host of the exposed projection. -/
theorem matched_prefix_of_exposed_opening_projection
    {n size : Nat} {first : Bool} {word : Fin n → Junction}
    {tail floor opening : List Ray}
    {outer : JunctionInterval n tail.reverse.length} {middle : JunctionInterval n size}
    {layout : TunnelWallOrder first word} (route : outer.RayProjection middle layout)
    (reads : ∀ j, word (outer.junction j) = (tail.reverse.get j).junction)
    (wordRead : List.ofFn (middle.letters word) =
      valleyLabels floor ++ [Junction.west] ++ valleyLabels opening)
    (page : middle.start%2 = (outer.start+tail.reverse.length+1)%2)
    (phase : tunnelPhase first word (middle.gap 0) =
      tunnelPhase first word (outer.gap (Fin.last tail.reverse.length)))
    (start : route.host 0 = Fin.last tail.reverse.length)
    (exposed : route.StartWallExposedAt (Fin.last tail.reverse.length))
    {k : Nat} (finish : (route.host (Fin.last size)).val = k)
    (least : ∀ p, k ≤ (route.host p).val) :
    let marker := if tunnelPhase first word (middle.gap 0) then Ray.north else Ray.south
    let rays := opening.map Ray.reflectRows
    ∃ near far unused : List Ray, ∃ cut : Int,
      tail = (near ++ far) ++ unused ∧ unused.length = k ∧
      Arrangable 0 cut near floor ∧
      Arrangable (-cut-marker.turn)
        (balance (floor ++ marker :: rays)-balance (near ++ far)) far rays := by
  obtain ⟨within,readSuffix,adjusted⟩ := route.adjusted_match_of_exposed_start_on_suffix reads page phase
    start exposed finish least
  have fitted := adjusted.indexed_match_across_single_west readSuffix wordRead
  obtain ⟨placement,skips,labels,levels⟩ := fitted
  obtain ⟨near,far,cut,readMatched,nearMatch,farMatch⟩ :=
    split_indexed_match_at_skipped_ray placement skips labels levels
  let unused := (tail.reverse.take k).reverse
  have split : tail = (tail.reverse.drop k).reverse ++ unused := by
    have h := congrArg List.reverse (List.take_append_drop k tail.reverse)
    simpa only [unused,List.reverse_append,List.reverse_reverse] using h.symm
  have fits : k ≤ tail.length := by
    have bounded := least 0
    simpa only [start,Fin.val_last,List.length_reverse] using bounded
  have len : unused.length = k := by
    simp only [unused,List.length_reverse,List.length_take,min_eq_left fits]
  exact ⟨near,far,unused,cut,split.trans (congrArg (· ++ unused) readMatched),len,
    nearMatch,readMatched ▸ farMatch⟩


/-- A projection that visits a smallest host after crossing the opening
can be clipped at that visit. The clipped word uses only the opening
rays traversed before the visit. -/
theorem matched_prefix_of_opening_projection_at_lowest_host
    {n size : Nat} {first : Bool} {word : Fin n → Junction} {tail floor opening : List Ray}
    {outer : JunctionInterval n tail.reverse.length} {middle : JunctionInterval n size}
    {layout : TunnelWallOrder first word} (route : outer.RayProjection middle layout)
    (reads : ∀ j, word (outer.junction j) = (tail.reverse.get j).junction)
    (wordRead : List.ofFn (middle.letters word) =
      valleyLabels floor ++ [Junction.west] ++ valleyLabels opening)
    (page : middle.start%2 = (outer.start+tail.reverse.length+1)%2)
    (phase : tunnelPhase first word (middle.gap 0) =
      tunnelPhase first word (outer.gap (Fin.last tail.reverse.length)))
    (start : route.host 0 = Fin.last tail.reverse.length)
    (exposed : route.StartWallExposedAt (Fin.last tail.reverse.length))
    (p : Fin (size+1)) (pastTurn : floor.length+1 ≤ p.val)
    (least : ∀ q, (route.host p).val ≤ (route.host q).val) :
    let marker := if tunnelPhase first word (middle.gap 0) then Ray.north else Ray.south
    let rays := (opening.take (p.val-(floor.length+1))).map Ray.reflectRows
    ∃ near far unused : List Ray, ∃ cut : Int,
      tail = (near ++ far) ++ unused ∧ unused.length = (route.host p).val ∧
      Arrangable 0 cut near floor ∧ Arrangable (-cut-marker.turn)
        (balance (floor ++ marker :: rays)-balance (near ++ far)) far rays := by
  have within : p.val ≤ size := Nat.le_of_lt_succ p.isLt
  let clipped := route.takePrefix p.val within
  have prefixRead : List.ofFn ((middle.takePrefix p.val within).letters word) =
      (List.ofFn (middle.letters word)).take p.val := by
    apply List.ext_getElem
    · simp only [List.length_ofFn,List.length_take,min_eq_left within]
    · intro i _ _
      rw [List.getElem_ofFn,List.getElem_take,List.getElem_ofFn]
      rfl
  have clippedRead : List.ofFn ((middle.takePrefix p.val within).letters word) =
      valleyLabels floor ++ [Junction.west] ++ valleyLabels (opening.take (p.val-(floor.length+1))) := by
    rw [prefixRead,wordRead,List.take_append]
    have turnAt : (valleyLabels floor ++ [Junction.west]).length = floor.length+1 := by
      simp only [valleyLabels,List.length_append,List.length_map,List.length_singleton]
    have prefixFits : (valleyLabels floor ++ [Junction.west]).length ≤ p.val := turnAt ▸ pastTurn
    rw [List.take_of_length_le prefixFits,turnAt]
    exact congrArg ((valleyLabels floor ++ [Junction.west]) ++ ·) List.map_take.symm
  have clippedStart : clipped.host 0 = Fin.last tail.reverse.length := start
  have clippedExposed : clipped.StartWallExposedAt (Fin.last tail.reverse.length) := by
    intro j side left right
    exact exposed (j.castLE within) side left right
  have clippedFinish : (clipped.host (Fin.last p.val)).val = (route.host p).val := by
    have index : (Fin.last p.val).castLE (Nat.succ_le_succ within) = p := Fin.ext rfl
    change (route.host ((Fin.last p.val).castLE _)).val = _
    rw [index]
  exact matched_prefix_of_exposed_opening_projection clipped reads clippedRead page phase clippedStart
    clippedExposed clippedFinish (fun q => least (q.castLE (Nat.succ_le_succ within)))

/-- If the opening continuation visits a lower host than the earlier floor,
its minimum host is reached after the turn and certifies a split match. -/
theorem matched_prefix_of_opening_projection_below_floor_hosts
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
    (lower : ∀ q, (openingProjection.host (Fin.last count)).val < (floorProjection.host q).val) :
    let marker := if tunnelPhase first w.get suffix.entry.castSucc then Ray.north else Ray.south
    ∃ traversed ≤ count, ∃ near far unused : List Ray, ∃ cut : Int,
      let rays := (left.reverse.take traversed).map Ray.reflectRows
      intervals.tailRays = (near ++ far) ++ unused ∧
      unused.length ≤ (openingProjection.host (Fin.last count)).val ∧
      Arrangable 0 cut near intervals.priorRays.reverse ∧ Arrangable (-cut-marker.turn)
        (balance (intervals.priorRays.reverse ++ marker :: rays)-balance (near ++ far)) far rays := by
  classical
  let outer := reverseRayRun intervals.tailRays intervals.tail
  let prior := reverseRayRun intervals.priorRays intervals.prior
  let reversedWord := fun i : Fin w.length => (w.get i.rev).reverseTurn
  let size := intervals.priorRays.reverse.length+1+count
  obtain ⟨whole,readStart,_,wordRead,route,startAt,ends,exposed,page,phase⟩ :=
    exposed_projection_through_opening pos suffix intervals terminalLater entryRay departureRay aligned
      floorProjection start short openingProjection joinHost
  have reads (j : Fin intervals.tailRays.reverse.length) :
      reversedWord (outer.junction j) = (intervals.tailRays.reverse.get j).junction :=
    reverseRayRun_read intervals.tailRays intervals.tail intervals.tailReads j
  have rays (j : Fin intervals.tailRays.reverse.length) :
      (reversedWord (outer.junction j)).switchWalls = true := by
    rw [reads]
    cases intervals.tailRays.reverse.get j <;> rfl
  have priorStart : prior.start = suffix.entry.rev.val+1 :=
    (reversed_tail_boundary intervals.tail intervals.prior layout intervals.tailAt intervals.priorAt
      entryRay departureRay aligned.page aligned.inner aligned.innerPhase).2.1
  have priorSize : intervals.priorRays.reverse.length ≤ size := by dsimp [size]; omega
  let early := route.takePrefix intervals.priorRays.reverse.length priorSize
  have sameStart : (whole.takePrefix intervals.priorRays.reverse.length priorSize).start = prior.start :=
    readStart.trans priorStart.symm
  let transported : outer.RayProjection prior layout.reverse := early.reindex rfl rfl rfl sameStart
  have hostRead (q : Fin (intervals.priorRays.reverse.length+1)) :
      transported.host q = early.host q :=
    Fin.ext (early.reindex_host_val rfl rfl rfl sameStart q)
  have earlyHosts q : early.host q = floorProjection.host q :=
    (hostRead q).symm.trans (transported.host_eq_of_start floorProjection rays
      ((hostRead 0).trans (startAt.trans start.symm)) q)
  obtain ⟨p,_,minimal⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (size+1)))
    (fun p => (route.host p).val) ⟨0,Finset.mem_univ _⟩
  have least q : (route.host p).val ≤ (route.host q).val := minimal q (Finset.mem_univ _)
  have minBound : (route.host p).val ≤ (openingProjection.host (Fin.last count)).val := by
    rw [← ends]
    exact least (Fin.last size)
  have pastTurn : intervals.priorRays.reverse.length+1 ≤ p.val := by
    by_contra! before
    let q : Fin (intervals.priorRays.reverse.length+1) := ⟨p.val,before⟩
    have eq : q.castLE (Nat.succ_le_succ priorSize) = p := Fin.ext rfl
    have same := earlyHosts q
    change route.host (q.castLE (Nat.succ_le_succ priorSize)) = floorProjection.host q at same
    rw [eq] at same
    rw [same] at minBound
    exact (lower q).not_ge minBound
  obtain ⟨near,far,unused,cut,split,len,nearMatch,farMatch⟩ :=
    matched_prefix_of_opening_projection_at_lowest_host route reads wordRead page phase startAt exposed
      p pastTurn least
  have oriented : tunnelPhase (tunnelPhase first w.get (Fin.last w.length)) reversedWord (whole.gap 0) =
      tunnelPhase first w.get suffix.entry.castSucc := by
    have gap : whole.gap 0 = suffix.entry.rev.succ := Fin.ext (by simpa [JunctionInterval.gap] using readStart)
    rw [show reversedWord = _ from rfl,phase_reverse,gap]
    simp only [Fin.rev_succ,Fin.rev_rev]
  let traversed := p.val-(intervals.priorRays.reverse.length+1)
  have fits : traversed ≤ count := by
    have bound := p.isLt
    change p.val < size+1 at bound
    dsimp [traversed,size] at *
    omega
  refine ⟨traversed,fits,near,far,unused,cut,split,(len.trans_le minBound),nearMatch,?_⟩
  have phaseRead : tunnelPhase (tunnelPhase first w.get (Fin.last w.length))
      (fun i : Fin w.length => (w.get i.rev).reverseTurn) (whole.gap 0) =
        tunnelPhase first w.get suffix.entry.castSucc := oriented
  have cutLength : min (p.val-(intervals.priorRays.reverse.length+1)) count = traversed :=
    min_eq_left fits
  simpa only [phaseRead,List.take_take,cutLength] using farMatch

end MapFolding.GluingCandidate
