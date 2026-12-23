import MapFolding.ReturnBridgeRuns
import MapFolding.UnmarkedAscentExteriorCompleteness

/-! Locate equal ray labels forced by a crossing of a return shortcut. -/

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching TunnelWallOrder AlternatingRayContraction

private theorem ray_at_between {n : Nat} {word : Fin n → Junction} {rs : List Ray}
    (run : JunctionInterval n rs.length)
    (reads : ∀ j, word (run.junction j) = (rs.get j).junction)
    (i : Fin n) (lo : run.start ≤ i.val) (hi : i.val < run.start+rs.length) :
    (word i).switchWalls = true := by
  let j : Fin rs.length := ⟨i.val-run.start,by omega⟩
  have atI : run.junction j = i := Fin.ext (by change run.start+(i.val-run.start) = i.val; omega)
  rw [← atI,reads]
  cases rs.get j <;> rfl

private theorem UnmarkedAscentExteriorData.terminal_finishes_word {w : List Junction}
    (d : UnmarkedAscentExteriorData w) : d.terminal.start+d.ending.length = w.length := by
  have size := congrArg List.length d.read
  simp only [List.length_append,valleyLabels,List.length_map,List.length_cons,List.length_nil] at size
  have startFloor := d.pos.bStart
  have endFloor := d.pos.bEnd
  have startAscent := d.pos.cBeg
  have endAscent := d.pos.cEnd
  have startRight := d.pos.dBeg
  have endRight := d.outerEnd
  simp only [List.length_append,List.length_singleton] at endRight
  simp only [List.length_nil,Nat.add_zero] at endAscent
  have startTerminal := d.terminalStart
  omega

/-- A bridge later than the departure forces consecutive equal terminal rays
between the departure and the bridge. -/
theorem UnmarkedAscentExteriorData.terminal_bridge_repeats {w : List Junction}
    (d : UnmarkedAscentExteriorData w) {k : Fin w.length}
    (later : d.terminal.junction d.departure.edge < k)
    (page : (d.terminal.junction d.departure.edge).val%2 = k.val%2)
    (bridge : d.layout.JoinsTunnelInteriors k (d.terminal.junction d.departure.edge)) :
    HasEqualRayPairBetween w.get (d.terminal.junction d.departure.edge) k := by
  apply HasEqualRayPairBetween.of_returning_bridge later page _ bridge
  intro i lo hi
  apply ray_at_between d.terminal d.terminalReads i
  · exact (Nat.le_add_right _ _).trans lo
  · rw [d.terminal_finishes_word]
    exact i.isLt

/-- Two bridges in the opening run force consecutive equal rays between
them. -/
theorem UnmarkedAscentExteriorData.opening_bridges_repeat {w : List Junction}
    (d : UnmarkedAscentExteriorData w) {k cut : Fin w.length}
    (before : k < cut) (ends : cut.val < d.pos.e.val)
    (page : k.val%2 = cut.val%2)
    (kBridge : d.layout.JoinsTunnelInteriors k (d.terminal.junction d.departure.edge))
    (cutBridge : d.layout.JoinsTunnelInteriors cut (d.terminal.junction d.departure.edge)) :
    HasEqualRayPairBetween w.get k cut := by
  apply HasEqualRayPairBetween.of_two_bridges before page _ _ kBridge cutBridge
  · intro i _ hi
    apply ray_at_between d.pos.a d.pos.readA i
    · rw [d.pos.aStart]
      exact Nat.zero_le _
    · rw [d.pos.aEnd]
      exact hi.trans_lt ends
  · rw [d.terminalReads]
    cases d.ending.get d.departure.edge <;> rfl

/-- A bridge that precedes a floor return either comes from the opening run
or forces a repeated pair of floor rays. -/
theorem UnmarkedAscentExteriorData.earlier_floor_bridge_repeats {w : List Junction}
    (d : UnmarkedAscentExteriorData w) {k cut : Fin w.length}
    (before : k < cut) (ends : cut.val < d.pos.u.val)
    (page : k.val%2 = cut.val%2)
    (kBridge : d.layout.JoinsTunnelInteriors k (d.terminal.junction d.departure.edge))
    (cutBridge : d.layout.JoinsTunnelInteriors cut (d.terminal.junction d.departure.edge)) :
    k.val < d.pos.e.val ∨ HasEqualRayPairBetween w.get k cut := by
  by_cases early : k.val < d.pos.e.val
  · exact Or.inl early
  have departureRay : (w.get (d.terminal.junction d.departure.edge)).switchWalls = true := by
    rw [d.terminalReads]
    cases d.ending.get d.departure.edge <;> rfl
  have notAtOpening : k ≠ d.pos.e := by
    intro same
    have ray := kBridge.isRay departureRay
    rw [same,d.pos.eKind] at ray
    contradiction
  have notEqual : k.val ≠ d.pos.e.val := fun eq => notAtOpening (Fin.ext eq)
  refine Or.inr (HasEqualRayPairBetween.of_two_bridges before page ?_ departureRay kBridge cutBridge)
  intro i lo hi
  apply ray_at_between d.pos.b d.pos.readB i
  · rw [d.pos.bBeg]
    have : k.val ≤ i.val := lo
    omega
  · rw [d.pos.bEnd]
    exact hi.trans_lt ends


/-- An opening ray lies before the opening turn in the original traversal. -/
theorem UnmarkedAscentExteriorData.opening_cut_before_turn {w : List Junction}
    (d : UnmarkedAscentExteriorData w) (j : Fin d.left.reverse.length) :
    ((reverseRayRun d.left d.pos.a).junction j).rev.val < d.pos.e.val := by
  rw [reverseRayRun_junction,Fin.rev_rev,← d.pos.aEnd]
  exact Nat.add_lt_add_left ((j.cast List.length_reverse).rev.isLt) _

/-- A return through an earlier floor ray joins the same departure tunnels
as the floor entry, in the opposite traversal direction. -/
theorem UnmarkedAscentExteriorData.floor_return_joins_departure {w : List Junction}
    (d : UnmarkedAscentExteriorData w) (j : Fin d.intervals.priorRays.reverse.length)
    (route : (reverseRayRun d.intervals.tailRays d.intervals.tail).RayProjection
      ((reverseRayRun d.intervals.priorRays d.intervals.prior).takePrefix j.val j.isLt.le) d.layout.reverse)
    (finish : route.host (Fin.last j.val) = Fin.last d.intervals.tailRays.reverse.length)
    (inside : InsideTunnel
      (wallInterval d.layout.wallRank ((reverseRayRun d.intervals.priorRays d.intervals.prior).junction j).rev.castSucc)
      (wallInterval d.layout.wallRank (d.terminal.junction d.departure.edge).castSucc)) :
    d.layout.JoinsTunnelInteriors ((reverseRayRun d.intervals.priorRays d.intervals.prior).junction j).rev
      (d.terminal.junction d.departure.edge) := by
  let prior := reverseRayRun d.intervals.priorRays d.intervals.prior
  let outer := reverseRayRun d.intervals.tailRays d.intervals.tail
  let border := d.terminal.junction d.departure.edge
  have edgeAt : outer.gap (Fin.last d.intervals.tailRays.reverse.length) = border.rev.castSucc := by
    apply Fin.ext
    change w.length-(d.intervals.tail.start+d.intervals.tailRays.length)+d.intervals.tailRays.reverse.length = _
    have start := d.intervals.tailAt
    have fits := d.intervals.tail.fits
    have within := border.isLt
    simp only [Fin.val_castSucc,Fin.val_rev,List.length_reverse]
    change d.intervals.tail.start = border.val+1 at start
    omega
  have atEnd : (prior.takePrefix j.val j.isLt.le).gap (Fin.last j.val) = (prior.junction j).castSucc := Fin.ext rfl
  have held := route.contains (Fin.last j.val)
  change InsideTunnel (wallInterval d.layout.reverse.wallRank ((prior.takePrefix j.val j.isLt.le).gap
      (Fin.last j.val))) (wallInterval d.layout.reverse.wallRank (outer.gap (route.host (Fin.last j.val)))) at held
  rw [finish,atEnd,edgeAt] at held
  change InsideTunnel (wallInterval d.layout.wallRank (prior.junction j).castSucc.rev)
    (wallInterval d.layout.wallRank border.rev.castSucc.rev) at held
  exact Or.inl ⟨inside,by simpa only [Fin.rev_castSucc,Fin.rev_rev] using held⟩

/-- Every earlier floor cut precedes the central west turn. -/
theorem UnmarkedAscentExteriorData.floor_cut_before_west {w : List Junction}
    (d : UnmarkedAscentExteriorData w) (j : Fin d.intervals.priorRays.reverse.length) :
    ((reverseRayRun d.intervals.priorRays d.intervals.prior).junction j).rev.val < d.pos.u.val := by
  rw [reverseRayRun_junction,Fin.rev_rev]
  change d.intervals.prior.start+(j.cast List.length_reverse).rev.val < d.pos.u.val
  have idx := (j.cast List.length_reverse).rev.isLt
  have before := d.intervals.priorAt
  have atEntry := d.suffix.entryAt
  have ends := d.suffix.finish
  omega


/-- A bridge through the terminal departure cannot occur two rays later.
The intervening ray is on the page of the first descent ray, and would
place the gap after departure back inside the ascent. -/
theorem UnmarkedAscentExteriorData.terminal_bridge_at_least_four_later
    {w : List Junction} (d : UnmarkedAscentExteriorData w) {k : Fin w.length}
    (later : d.terminal.junction d.departure.edge < k)
    (page : (d.terminal.junction d.departure.edge).val%2 = k.val%2)
    (bridge : d.layout.JoinsTunnelInteriors k (d.terminal.junction d.departure.edge)) :
    (d.terminal.junction d.departure.edge).val+3 < k.val := by
  let border := d.terminal.junction d.departure.edge
  have ends : border.val < k.val := later
  change border.val%2 = k.val%2 at page
  change border.val+3 < k.val
  by_contra! near
  have spacing : k.val = border.val+2 := by omega
  let q : Fin w.length := ⟨border.val+1,by have := k.isLt; omega⟩
  have qStart : q.castSucc = border.succ := Fin.ext rfl
  have qEnd : q.succ = k.castSucc := Fin.ext spacing.symm
  have qRay : (w.get q).switchWalls = true := by
    apply ray_at_between d.terminal d.terminalReads q
    · change d.terminal.start ≤ d.terminal.start+d.departure.edge.val+1
      omega
    · rw [d.terminal_finishes_word]
      exact q.isLt
  let r : Fin (d.before ++ [d.last]).length := ⟨0,by simp⟩
  let firstRay := d.pos.d.junction r
  have firstKind : (w.get firstRay).switchWalls = true := by
    rw [show firstRay = d.pos.d.junction r from rfl,d.pos.readD]
    cases (d.before ++ [d.last]).get r <;> rfl
  have startFirst : firstRay.castSucc = d.pos.d.gap 0 := Fin.ext rfl
  have endFirst : firstRay.succ = d.pos.d.gap r.succ := (d.pos.d.gap_succ r).symm
  have firstPage : firstRay.val%2 = q.val%2 := by
    have beg := d.pos.dBeg
    have deptPage := d.departure.page
    change border.val%2 = d.pos.v.val%2 at deptPage
    change (d.pos.d.start+0)%2 = (border.val+1)%2
    omega
  have distinct : firstRay ≠ q := by
    have start := d.terminalStart
    have endRight := d.outerEnd
    have length : 0 < (d.before ++ [d.last]).length := r.isLt
    apply Fin.ne_of_lt
    change d.pos.d.start+0 < d.terminal.start+d.departure.edge.val+1
    omega
  have endInside : InsideTunnel (wallInterval d.layout.wallRank border.castSucc)
      (wallInterval d.layout.wallRank firstRay.castSucc) := by
    have held := d.departure.route.contains (Fin.last d.departure.edge.val)
    have endGap : (d.terminal.takePrefix d.departure.edge.val d.departure.edge.isLt.le).gap
        (Fin.last d.departure.edge.val) = border.castSucc := Fin.ext rfl
    rwa [ContainsGap,endGap,d.departure.finish,← startFirst] at held
  have inner : InsideTunnel (wallInterval d.layout.wallRank k.castSucc)
      (wallInterval d.layout.wallRank border.castSucc) := by
    rcases bridge with forward | backward
    · exact forward.1
    · have across := backward.1
      rw [← qEnd,← qStart] at across
      have width := d.layout.ordered q.succ
      rcases ray_tunnels_disjoint d.layout qRay with below | above <;>
        simp only [InsideTunnel,BelowTunnel,wallInterval,Fin.lt_def] at * <;> omega
  have postInFirst : InsideTunnel (wallInterval d.layout.wallRank q.succ)
      (wallInterval d.layout.wallRank firstRay.castSucc) := by
    rw [qEnd]
    exact ⟨endInside.1.trans inner.1,inner.2.trans endInside.2⟩
  have beforeIn := (ray_interiors_iff_of_noncrossing distinct firstPage firstKind d.layout.ordered
    d.layout.laminar (d.layout.step firstRay) (d.layout.links _ _ distinct firstPage)).mpr (Or.inl postInFirst)
  have adjacent : d.pos.u.val+1 = d.pos.v.val := d.pos.cBeg.symm.trans (by simpa using d.pos.cEnd)
  obtain ⟨projection⟩ := exists_unmarked_floor_projection d.pos.d d.suffix.floor d.layout
    d.pos.readD d.suffix.reads d.suffix.balanced d.pos.uKind d.pos.vKind d.finalKind d.suffix.entryAt
    d.suffix.finish adjacent d.pos.dBeg d.outerEnd d.suffix.inside d.suffix.outside d.suffix.begins
  have descentRays (i : Fin (d.before ++ [d.last]).length) :
      (w.get (d.pos.d.junction i)).switchWalls = true := by
    rw [d.pos.readD]
    cases (d.before ++ [d.last]).get i <;> rfl
  have under := projection.hosts_inside_ascent descentRays d.pos.vKind d.pos.dBeg d.suffix.inside
  rw [qStart,startFirst,endFirst] at beforeIn
  apply d.departure.outside
  rcases beforeIn with zero | one
  · exact ⟨(under 0).1.trans zero.1,zero.2.trans (under 0).2⟩
  · exact ⟨(under r.succ).1.trans one.1,one.2.trans (under r.succ).2⟩

end MapFolding.GluingCandidate
