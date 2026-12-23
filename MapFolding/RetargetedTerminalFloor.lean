import MapFolding.TerminalReentryRetarget

/-! Follow the original exterior floor to a retargeted terminal departure. -/

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching TunnelWallOrder

private theorem UnmarkedAscentExteriorData.length_before_final_east
    {w : List Junction} (d : UnmarkedAscentExteriorData w) :
    (valleyLabels d.left ++ [Junction.east] ++ valleyLabels d.floor ++ [Junction.west,Junction.east] ++
      valleyLabels (d.before ++ [d.last])).length = d.finalEast.val := by
  have length := congrArg List.length d.read
  have finish := d.terminal_finishes_word
  have start := d.terminalStart
  simp only [valleyLabels,List.length_append,List.length_map,List.length_cons,List.length_nil] at length ⊢
  omega

/-- Dropping the word at a later terminal ray reads exactly the
remaining terminal labels. -/
theorem UnmarkedAscentExteriorData.retargeted_tail_word {w : List Junction}
    (d : UnmarkedAscentExteriorData w) {reentry : Fin w.length} (after : d.finalEast < reentry) :
    w.drop (reentry.val+1) =
      valleyLabels (d.ending.drop (reentry.val+1-d.terminal.start)) := by
  let prefixWord := valleyLabels d.left ++ [Junction.east] ++ valleyLabels d.floor ++
    [Junction.west,Junction.east] ++ valleyLabels (d.before ++ [d.last])
  have size : prefixWord.length = d.finalEast.val := d.length_before_final_east
  have read : w = (prefixWord ++ [Junction.east]) ++ valleyLabels d.ending := d.read
  have skip : prefixWord.length+1 ≤ reentry.val+1 := by
    rw [size]
    exact Nat.succ_le_succ after.le
  have all := congrArg (List.drop (reentry.val+1)) read
  rw [List.drop_append] at all
  have baseLength : (prefixWord ++ [Junction.east]).length = d.terminal.start := by
    simp only [List.length_append,List.length_singleton,size,d.terminalStart]
  have gone : (prefixWord ++ [Junction.east]).drop (reentry.val+1) = [] :=
    List.drop_eq_nil_of_le (by simpa using skip)
  rw [gone,List.nil_append,baseLength] at all
  simpa only [valleyLabels,← List.map_drop] using all

/-- The floor and descent words are unchanged by deleting the earlier
terminal excursion. -/
theorem UnmarkedAscentExteriorData.retargeted_word {w : List Junction}
    (d : UnmarkedAscentExteriorData w) {reentry : Fin w.length} (after : d.finalEast < reentry) :
    w.take d.finalEast.val ++ Junction.east :: w.drop (reentry.val+1) =
      valleyLabels d.left ++ [Junction.east] ++ valleyLabels d.floor ++ [Junction.west,Junction.east] ++
      valleyLabels (d.before ++ [d.last]) ++ [Junction.east] ++
      valleyLabels (d.ending.drop (reentry.val+1-d.terminal.start)) := by
  let prefixWord := valleyLabels d.left ++ [Junction.east] ++ valleyLabels d.floor ++
    [Junction.west,Junction.east] ++ valleyLabels (d.before ++ [d.last])
  have size : prefixWord.length = d.finalEast.val := d.length_before_final_east
  have read : w = (prefixWord ++ [Junction.east]) ++ valleyLabels d.ending := d.read
  have leading : w.take d.finalEast.val = prefixWord := by
    rw [← size]
    have all := congrArg (List.take prefixWord.length) read
    simpa only [List.append_assoc,List.take_append_of_le_length le_rfl,List.take_length] using all
  rw [leading,d.retargeted_tail_word after]
  simp only [List.append_assoc,List.singleton_append,prefixWord]

private theorem UnmarkedAscentExteriorData.floor_suffix_of_retained_prefix
    {w reduced : List Junction} (d : UnmarkedAscentExteriorData w)
    {shorter : TunnelWallOrder d.first reduced.get}
    (pos : ThreeTurnRayPositions reduced d.left d.floor [] (d.before ++ [d.last]))
    (read : ∀ (k : Fin reduced.length) (before : k.val < d.finalEast.val),
      reduced.get k = w.get ⟨k.val,before.trans d.finalEast.isLt⟩)
    (col : Fin (reduced.length+1) → Fin (w.length+1))
    (sameCol : ∀ p, p.val ≤ d.finalEast.val → (col p).val = p.val)
    (ranks : ∀ a b, shorter.wallRank a < shorter.wallRank b ↔
      d.layout.wallRank (a.1,col a.2) < d.layout.wallRank (b.1,col b.2)) :
    ∃ suffix : UnmarkedFloorSuffix pos.b pos.d shorter pos.e pos.u pos.v,
      suffix.prefixRays = d.suffix.prefixRays ∧ suffix.entry.val = d.suffix.entry.val := by
  let old := d.suffix
  have base : pos.b.start = d.pos.b.start := pos.bStart.trans d.pos.bStart.symm
  have west : pos.u.val = d.pos.u.val := by
    have h := pos.bEnd
    have old := d.pos.bEnd
    omega
  have east : pos.v.val = d.pos.v.val := by
    have h := pos.cBeg
    have old := d.pos.cBeg
    have h' := pos.cEnd
    have old' := d.pos.cEnd
    simp only [List.length_nil,Nat.add_zero] at h' old'
    omega
  have opening : pos.e.val = d.pos.e.val := by
    have h := pos.bBeg
    have old := d.pos.bBeg
    omega
  have descent : pos.d.start = d.pos.d.start := by
    have h := pos.dBeg
    have old := d.pos.dBeg
    omega
  have westBeforeAscent : d.pos.u.val < d.pos.v.val := by
    have near := d.pos.cBeg
    have far := d.pos.cEnd
    simp only [List.length_nil,Nat.add_zero] at far
    omega
  have afterFloor : d.pos.v.val < d.finalEast.val := by
    have begins := d.pos.dBeg
    have ends := d.outerEnd
    omega
  have beforeWest : old.entry.val < d.pos.u.val := by
    have beginAt := old.entryAt
    have endAt := old.finish
    omega
  let floor' : JunctionInterval reduced.length old.rays.length := ⟨old.floor.start,by
    rw [old.finish,← west]
    exact pos.u.isLt.le⟩
  let entry' : Fin reduced.length := ⟨old.entry.val,by rw [← west] at beforeWest; exact beforeWest.trans pos.u.isLt⟩
  have kept {p : Fin (reduced.length+1)} {q : Fin (w.length+1)}
      (atQ : p.val = q.val) (before : q.val ≤ d.finalEast.val) : col p = q :=
    Fin.ext ((sameCol p (atQ ▸ before)).trans atQ)
  have floorCol (p : Fin (old.rays.length+1)) : col (floor'.gap p) = old.floor.gap p := by
    apply kept rfl
    have bound := p.isLt
    change old.floor.start+p.val ≤ d.finalEast.val
    have ends := old.finish
    omega
  have ascentCol : col pos.v.castSucc = d.pos.v.castSucc := kept east afterFloor.le
  have under {p q : Fin (reduced.length+1)}
      (held : InsideTunnel (wallInterval d.layout.wallRank (col p)) (wallInterval d.layout.wallRank (col q))) :
      InsideTunnel (wallInterval shorter.wallRank p) (wallInterval shorter.wallRank q) :=
    ⟨(ranks (false,q) (false,p)).mpr held.1,(ranks (true,p) (true,q)).mpr held.2⟩
  have beforeEntry : old.entry.val < d.finalEast.val := beforeWest.trans (westBeforeAscent.trans afterFloor)
  have sameEntry : reduced.get entry' = w.get old.entry := read entry' beforeEntry
  have entryCol : col entry'.castSucc = old.entry.castSucc := kept rfl beforeEntry.le
  have openingUnder : d.pos.e.val+1 ≤ d.finalEast.val := by
    have begins := d.pos.bBeg
    have ends := d.pos.bEnd
    omega
  let newSuffix : UnmarkedFloorSuffix pos.b pos.d shorter pos.e pos.u pos.v := {
    prefixRays := old.prefixRays
    rays := old.rays
    split := old.split
    floor := floor'
    offset := base.symm ▸ old.offset
    entry := entry'
    entryAt := old.entryAt
    finish := old.finish.trans west.symm
    reads := fun j => by
      have bound := j.isLt
      have fits : (floor'.junction j).val < d.finalEast.val := by
        change old.floor.start+j.val < d.finalEast.val
        have ends := old.finish
        omega
      exact (read _ fits).trans (old.reads j)
    balanced := old.balanced
    inside := fun p => under (by rw [floorCol,ascentCol]; exact old.inside p)
    outside := by
      rw [sameEntry]
      rcases old.outside with below | above
      · exact Or.inl ((ranks ((w.get old.entry).switchWalls,entry'.castSucc) (false,pos.v.castSucc)).mpr
          (by rw [entryCol,ascentCol]; exact below))
      · exact Or.inr ((ranks (true,pos.v.castSucc) ((w.get old.entry).switchWalls,entry'.castSucc)).mpr
          (by rw [entryCol,ascentCol]; exact above))
    begins := by
      apply under
      rw [floorCol,kept (q := d.pos.d.gap 0) (by simpa only [gap,Fin.val_zero,Nat.add_zero] using descent)]
      · exact old.begins
      · have ends := d.outerEnd
        change d.pos.d.start+0 ≤ d.finalEast.val
        omega
    openingIfFull := fun full => by
      apply under
      rw [kept (q := d.pos.e.succ) (congrArg (·+1) opening) openingUnder,
        kept (q := d.pos.v.succ) (congrArg (·+1) east) afterFloor]
      exact old.openingIfFull full }
  exact ⟨newSuffix,rfl,rfl⟩

private theorem interval_eq_of_start {n size : Nat} {a b : JunctionInterval n size}
    (start : a.start = b.start) : a = b := by
  cases a
  cases b
  simp_all

/-- After retargeting, the later terminal continuation matches the
same exterior floor or there is another exterior stop. -/
def FarTerminalFloorContinuation
    {w : List Junction} (d : UnmarkedAscentExteriorData w) (reentry anchor : Fin w.length) : Prop :=
  let reduced := w.take d.finalEast.val ++ Junction.east :: w.drop (reentry.val+1)
  (MatchedTerminalDeparture reduced ∧
    ∃ net, Arrangable 0 net (d.ending.drop (anchor.val-d.terminal.start)) d.suffix.prefixRays.reverse) ∨
  ∃ next : UnmarkedAscentExteriorData reduced, reduced.length < w.length ∧
    next.left = d.left ∧ next.floor = d.floor ∧
    next.ending = d.ending.drop (reentry.val+1-d.terminal.start) ∧
    next.suffix.prefixRays = d.suffix.prefixRays ∧ next.suffix.entry.val = d.suffix.entry.val ∧
    next.departure.edge.val = anchor.val-reentry.val-1 ∧ ExteriorTerminalStops next.layout next.intervals

theorem FarTerminalShortening.exterior_floor
    {w : List Junction} {d : UnmarkedAscentExteriorData w} {reentry anchor : Fin w.length}
    (cut : FarTerminalShortening d reentry anchor)
    (after : d.finalEast < reentry) (before : reentry < anchor) :
    FarTerminalFloorContinuation d reentry anchor := by
  let reduced := w.take d.finalEast.val ++ Junction.east :: w.drop (reentry.val+1)
  let ending := d.ending.drop (reentry.val+1-d.terminal.start)
  obtain ⟨_,shorter,layout,col,locations,ranks,outer,terminal,ascent,outerAt,terminalAt,ascentAt,departure,atAnchor⟩ := cut
  have read := d.retargeted_word after
  obtain ⟨pos⟩ := three_turn_ray_positions (w := reduced) (trailing := [Junction.east] ++ valleyLabels ending)
    d.left d.floor [] (d.before ++ [d.last]) (by simpa [reduced,ending,List.append_assoc,valleyLabels] using read)
  have leftReads (k : Fin reduced.length) (before : k.val < d.finalEast.val) :
      reduced.get k = w.get ⟨k.val,before.trans d.finalEast.isLt⟩ := by
    have prefixFits := d.finalEast.isLt.le
    have inTake : k.val < (w.take d.finalEast.val).length := by
      simpa only [List.length_take_of_le prefixFits] using before
    change ((w.take d.finalEast.val) ++ .east :: w.drop (reentry.val+1))[k.val]'k.isLt = _
    rw [List.getElem_append_left inTake,List.getElem_take]
    rfl
  obtain ⟨suffix,floorKept,entryKept⟩ := d.floor_suffix_of_retained_prefix pos leftReads col
    (fun p kept => (locations p).trans (ite_eq_left kept)) ranks
  let descentPrefix := valleyLabels d.left ++ [Junction.east] ++ valleyLabels d.floor ++
    [Junction.west,Junction.east] ++ valleyLabels (d.before ++ [d.last])
  obtain ⟨finalEast,finalAt,finalKind⟩ := turn_at_append (w := reduced) (pre := descentPrefix)
    (turn := Junction.east) (post := valleyLabels ending) (by simpa [descentPrefix,List.append_assoc] using read)
  obtain ⟨terminal',starts,reads⟩ := ray_interval_of_append (w := reduced)
    (pre := descentPrefix ++ [Junction.east]) (rays := ending) (post := [])
    (by simpa [descentPrefix,List.append_assoc] using read)
  have descentSize : descentPrefix.length = d.finalEast.val := d.length_before_final_east
  have ascentSame : pos.v = ascent := Fin.ext (by
    have beginFloor := pos.bStart
    have oldBegin := d.pos.bStart
    have west := pos.bEnd
    have oldWest := d.pos.bEnd
    have near := pos.cBeg
    have oldNear := d.pos.cBeg
    have far := pos.cEnd
    have oldFar := d.pos.cEnd
    simp only [List.length_nil,Nat.add_zero] at far oldFar
    omega)
  have outerSame : pos.d = outer := by
    have newAt := pos.dBeg
    have oldAt := d.pos.dBeg
    have h : pos.d.start = outer.start := by rw [newAt,ascentSame,ascentAt,outerAt,oldAt]
    exact interval_eq_of_start h
  have terminalSame : terminal' = terminal := by
    have h := d.terminalStart
    have atTurn : terminal'.start = terminal.start := by
      simpa only [terminalAt,descentSize,List.length_append,List.length_singleton,h] using starts
    exact interval_eq_of_start atTurn
  subst outer
  subst ascent
  subst terminal
  have terminalStart : terminal'.start = finalEast.val+1 := by
    simpa only [finalAt,List.length_append,List.length_singleton] using starts
  have outerEnd : pos.d.start+(d.before ++ [d.last]).length = finalEast.val := by
    rw [outerAt,finalAt,descentSize]
    exact d.outerEnd
  have entryRay := (floor_entry_is_ray_iff_exterior_nonempty pos suffix).mpr
    (by rw [floorKept,d.intervals.prefixRead]; simp)
  obtain ⟨intervals⟩ := terminal_exterior_intervals_of_departure layout pos suffix terminal' finalKind
    outerEnd terminalStart reads departure entryRay
  have aligned := terminal_departure_aligns_floor_entry layout pos suffix terminal' finalKind
    outerEnd terminalStart reads departure
  have depRay : (reduced.get (terminal'.junction departure.edge)).switchWalls = true := by
    rw [reads]
    cases ending.get departure.edge <;> rfl
  have entryBefore : suffix.entry.val < (terminal'.junction departure.edge).val := by
    change suffix.entry.val < terminal'.start+departure.edge.val
    have old := d.suffix.entryAt
    have endFloor := d.suffix.finish
    have near := d.pos.cBeg
    have far := d.pos.cEnd
    have descentStart := d.pos.dBeg
    have descentEnd := d.outerEnd
    have terminalOld := d.terminalStart
    rw [terminalAt]
    simp only [List.length_nil,Nat.add_zero] at far
    omega
  rcases intervals.reaches_or_stops aligned entryRay depRay entryBefore with reaches | stays
  · have fit := arrangable_of_projected_terminal_continuation layout pos suffix terminal' finalKind
      outerEnd terminalStart reads departure entryRay intervals.prefixRead intervals.prior
      intervals.tail intervals.priorAt intervals.tailAt intervals.priorReads intervals.tailReads reaches
    have tailFit : Arrangable 0 (balance intervals.priorRays-balance intervals.tailRays)
        (ending.drop departure.edge.val) suffix.prefixRays.reverse :=
      intervals.continues.symm ▸ fit
    have atSplit : (reentry.val+1-d.terminal.start)+(anchor.val-reentry.val-1) = anchor.val-d.terminal.start := by
      have begins := d.terminalStart
      have order : d.finalEast.val < reentry.val := after
      have later : reentry.val < anchor.val := before
      omega
    exact Or.inl ⟨MatchedTerminalDeparture.of_matched_extension layout pos suffix terminal' finalKind
      outerEnd terminalStart reads departure tailFit read,
      _,by simpa only [ending,atAnchor,List.drop_drop,atSplit,floorKept] using tailFit⟩
  · exact Or.inr ⟨⟨d.left,d.floor,d.before,ending,d.last,d.markedOpening,d.first,layout,pos,suffix,terminal',
      finalEast,finalKind,outerEnd,terminalStart,reads,departure,intervals,read⟩,
      shorter,rfl,rfl,rfl,floorKept,entryKept,atAnchor,stays⟩

end MapFolding.GluingCandidate
