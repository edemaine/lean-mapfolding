import MapFolding.NearTerminalReturn
import MapFolding.FarTerminalValleyShortcut
import MapFolding.FarAscentReentry
import MapFolding.FarTerminalLength

/-! Follow a later visit to the descent back to its re-entry ray. -/

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching TunnelWallOrder StackAssembly

/-- A return from the exterior to the first descent tunnel can be traced
back to an earlier entry. A near entry yields a ray shortcut between
the two cuts. A far entry supplies a match of the complete descent
and either exhibits a retained crossing or retargets the final east turn
and follows the exterior floor to the later departure. -/
def TerminalDescentReturn {w : List Junction} (d : UnmarkedAscentExteriorData w)
    (anchor : Fin w.length) : Prop :=
  ∃ reentry : Fin w.length,
    d.terminal.junction d.departure.edge < reentry ∧ reentry < anchor ∧
    ((reentry.val%2 = d.pos.v.val%2 ∧ d.pos.d.ContainsGap d.layout 0 reentry.succ ∧
      ¬ InsideTunnel (wallInterval d.layout.wallRank reentry.castSucc)
        (wallInterval d.layout.wallRank d.pos.v.castSucc) ∧
      NearTerminalReturn d reentry anchor) ∨
    ((d.before ++ [d.last]).length ≤ anchor.val-1-reentry.val ∧
      2*(d.before ++ [d.last]).length+3+(d.before ++ [d.last]).length%2 ≤ d.ending.length ∧
      reentry.val%2 = d.finalEast.val%2 ∧
      d.pos.d.ContainsGap d.layout (Fin.last (d.before ++ [d.last]).length) reentry.succ ∧
      ¬ InsideTunnel (wallInterval d.layout.wallRank reentry.castSucc)
        (wallInterval d.layout.wallRank d.finalEast.castSucc) ∧
      Arrangable 0 0 (d.before ++ [d.last]) (d.backwardTerminalSlice anchor reentry) ∧
      FarTerminalFloorBoundary d reentry ∧
      (∀ cut, FarTerminalFloorRay d cut reentry →
        2*(d.before ++ [d.last]).length+4+((d.before ++ [d.last]).length+1)%2 ≤ d.ending.length ∧
        FarAscentReentry d reentry ∧ FarTerminalValleyOutcome d cut reentry) ∧
      FarTerminalRetargetOutcome d reentry anchor ∧
      (FarTerminalShortening d reentry anchor → FarTerminalFloorContinuation d reentry anchor)))

/-- The bridge itself enters the first descent tunnel or closes a
return through that tunnel. -/
def TerminalDescentReentryAtBridge {w : List Junction} (d : UnmarkedAscentExteriorData w)
    (k : Fin w.length) : Prop :=
  (d.pos.d.ContainsGap d.layout 0 k.succ ∧
    ¬ InsideTunnel (wallInterval d.layout.wallRank k.castSucc)
      (wallInterval d.layout.wallRank d.pos.v.castSucc)) ∨
    TerminalDescentReturn d k

/-- A terminal gap that revisits the first descent tunnel after departure
can be traced back to a re-entry at one of the two descent endpoints. -/
theorem UnmarkedAscentExteriorData.descent_reentry_before {w : List Junction}
    (d : UnmarkedAscentExteriorData w) {anchor : Fin w.length}
    (later : (d.terminal.junction d.departure.edge).val+1 < anchor.val)
    (anchorPage : anchor.val%2 = d.pos.v.val%2)
    (outsideAscent : ¬ InsideTunnel (wallInterval d.layout.wallRank anchor.succ)
      (wallInterval d.layout.wallRank d.pos.v.castSucc))
    (under : d.pos.d.ContainsGap d.layout 0 anchor.castSucc) :
    TerminalDescentReturn d anchor := by
  let target := anchor.castSucc
  let border := d.terminal.junction d.departure.edge
  let a := (d.before ++ [d.last]).length
  let size := target.val-(border.val+1)
  let outer := reverseRayRun (d.before ++ [d.last]) d.pos.d
  let middle : JunctionInterval w.length size := ⟨w.length-target.val,by
    have inWord := target.isLt
    dsimp only [size]
    omega⟩
  let reversed := fun i : Fin w.length => (w.get i.rev).reverseTurn
  have rightMarked : 0 < (d.before ++ [d.last]).reverse.length := by simp
  have reads (i : Fin (d.before ++ [d.last]).reverse.length) :
      (reversed (outer.junction i)).switchWalls = true := by
    rw [show reversed (outer.junction i) = _ from reverseRayRun_read _ _ d.pos.readD i]
    cases (d.before ++ [d.last]).reverse.get i <;> rfl
  have outerEnd : outer.start+(d.before ++ [d.last]).reverse.length = d.pos.v.rev.val := by
    have starts := d.pos.dBeg
    have fits := d.pos.d.fits
    have bound := d.pos.v.isLt
    change w.length-(d.pos.d.start+a)+(d.before ++ [d.last]).reverse.length = _
    simp only [List.length_reverse,Fin.val_rev]
    change w.length-(d.pos.d.start+a)+a = _
    omega
  have distinct (i : Fin (d.before ++ [d.last]).reverse.length) (j : Fin size) :
      outer.junction i ≠ middle.junction j := by
    intro eq
    have vals := congrArg Fin.val (congrArg Fin.rev eq)
    rw [show outer.junction i = _ from reverseRayRun_junction _ _ _,Fin.rev_rev] at vals
    change d.pos.d.start+(i.cast List.length_reverse).rev.val = (middle.junction j).rev.val at vals
    have rightFits := (i.cast List.length_reverse).rev.isLt
    have rightEnd := d.outerEnd
    have terminalAt := d.terminalStart
    have topFits := target.isLt
    have cutFits := j.isLt
    change j.val < target.val-(border.val+1) at cutFits
    have departureAt : border.val = d.terminal.start+d.departure.edge.val := rfl
    simp only [middle,JunctionInterval.junction,Fin.val_rev] at vals
    omega
  have firstGap : (middle.gap 0).rev = target := Fin.ext (by
    have inside := target.isLt
    simp only [Fin.val_rev,JunctionInterval.gap,middle,Fin.val_zero,Nat.add_zero]
    omega)
  have laterSize : border.val+1 < target.val := later
  have terminalGap : (middle.gap (Fin.last size)).rev = border.succ := Fin.ext (by
    have bound := target.isLt
    simp only [Fin.val_rev,JunctionInterval.gap,middle,Fin.val_last,Fin.val_succ]
    dsimp only [size]
    omega)
  have nearGap : (outer.gap (Fin.last (d.before ++ [d.last]).reverse.length)).rev = d.pos.v.succ := by
    rw [reverseRayRun_gap,Fin.rev_rev,Fin.cast_last,Fin.rev_last]
    exact Fin.ext d.pos.dBeg
  have farGap : (outer.gap 0).rev = d.finalEast.castSucc := by
    rw [reverseRayRun_gap,Fin.rev_rev,Fin.cast_zero,Fin.rev_zero]
    exact Fin.ext d.outerEnd
  have beginning : outer.ContainsGap d.layout.reverse (Fin.last (d.before ++ [d.last]).reverse.length)
      (middle.gap 0) := by
    change InsideTunnel (wallInterval d.layout.wallRank (middle.gap 0).rev)
      (wallInterval d.layout.wallRank (outer.gap (Fin.last (d.before ++ [d.last]).reverse.length)).rev)
    rw [firstGap]
    rw [nearGap]
    have zero : d.pos.d.gap 0 = d.pos.v.succ := Fin.ext d.pos.dBeg
    simpa only [ContainsGap,zero] using under
  have adjacent : d.pos.u.val+1 = d.pos.v.val := d.pos.cBeg.symm.trans (by simpa using d.pos.cEnd)
  obtain ⟨floorProjection⟩ := exists_unmarked_floor_projection d.pos.d d.suffix.floor d.layout
    d.pos.readD d.suffix.reads d.suffix.balanced d.pos.uKind d.pos.vKind d.finalKind d.suffix.entryAt
    d.suffix.finish adjacent d.pos.dBeg d.outerEnd d.suffix.inside d.suffix.outside d.suffix.begins
  have descentRays (i : Fin a) : (w.get (d.pos.d.junction i)).switchWalls = true := by
    rw [d.pos.readD]
    cases (d.before ++ [d.last]).get i <;> rfl
  have descentInside := floorProjection.hosts_inside_ascent descentRays d.pos.vKind d.pos.dBeg d.suffix.inside
  have outerInside (i : Fin ((d.before ++ [d.last]).reverse.length+1)) :
      InsideTunnel (wallInterval d.layout.wallRank (outer.gap i).rev)
        (wallInterval d.layout.wallRank d.pos.v.castSucc) := by
    rw [reverseRayRun_gap,Fin.rev_rev]
    exact descentInside _
  obtain ⟨count,within,route,start,bounded⟩ := exists_maximal_ray_projection_of_distinct_cuts outer middle d.layout.reverse
    rightMarked reads distinct (Fin.last (d.before ++ [d.last]).reverse.length) beginning
  rcases bounded with full | ⟨exit,atExit,exits⟩
  · subst count
    have projection : outer.RayProjection middle d.layout.reverse := middle.takePrefix_all ▸ route
    have held := projection.contains (Fin.last size)
    change InsideTunnel (wallInterval d.layout.wallRank (middle.gap (Fin.last size)).rev)
      (wallInterval d.layout.wallRank (outer.gap (projection.host (Fin.last size))).rev) at held
    rw [terminalGap] at held
    have underAscent := outerInside (projection.host (Fin.last size))
    exact (d.departure.outside ⟨underAscent.1.trans held.1,held.2.trans underAscent.2⟩).elim
  subst count
  let r := (middle.junction exit).rev
  have rAt : r.val = target.val-1-exit.val := by
    simp only [r,Fin.val_rev,JunctionInterval.junction,middle]
    have targetFits := target.isLt
    have exitFits := exit.isLt
    dsimp only [size] at exitFits
    omega
  have before : border < r := by
    have exitFits := exit.isLt
    change border.val < r.val
    change exit.val < target.val-(border.val+1) at exitFits
    omega
  have strictlyBefore : r.val < target.val := by omega
  have held := route.contains (Fin.last exit.val)
  have exitAt : (middle.takePrefix exit.val within).gap (Fin.last exit.val) = (middle.junction exit).castSucc :=
    Fin.ext rfl
  change InsideTunnel (wallInterval d.layout.wallRank ((middle.takePrefix exit.val within).gap (Fin.last exit.val)).rev)
    (wallInterval d.layout.wallRank (outer.gap (route.host (Fin.last exit.val))).rev) at held
  rw [exitAt,Fin.rev_castSucc] at held
  have ordered : r < anchor := strictlyBefore
  have span : anchor.val-r.val-1 = exit.val := by
    have fits := exit.isLt
    change exit.val < target.val-(border.val+1) at fits
    change r.val = anchor.val-1-exit.val at rAt
    change border.val+1 < anchor.val at later
    change exit.val < anchor.val-(border.val+1) at fits
    omega
  let matchedPart : JunctionInterval w.length (anchor.val-r.val-1) := ⟨middle.start,by
    rw [span]
    exact (middle.takePrefix exit.val within).fits⟩
  let matchedRoute : outer.RayProjection matchedPart d.layout.reverse :=
    route.reindex rfl span.symm rfl rfl
  have hostRead (i : Fin (anchor.val-r.val-1+1)) :
      (matchedRoute.host i).val = (route.host (i.cast (congrArg (·+1) span))).val :=
    route.reindex_host_val rfl span.symm rfl rfl i
  have startMatch : matchedRoute.host 0 = Fin.last (d.before ++ [d.last]).reverse.length :=
    Fin.ext (by rw [hostRead,Fin.cast_zero,start])
  have matchedStart : matchedPart.start = anchor.rev.val+1 := by
    have := anchor.isLt
    change w.length-anchor.val = _
    simp only [Fin.val_rev]
    omega
  refine ⟨r,before,strictlyBefore,?_⟩
  rcases exits with ⟨finish,page,leaves⟩ | ⟨finish,page,leaves⟩
  · have farStart : outer.start+0 = d.finalEast.rev.val+1 := by
      have finishRight := d.outerEnd
      have dFits := d.pos.d.fits
      have turnFits := d.finalEast.isLt
      change w.length-(d.pos.d.start+a)+0 = _
      simp only [Fin.val_rev]
      change d.pos.d.start+a = d.finalEast.val at finishRight
      omega
    change (middle.junction exit).val%2 ≠ (outer.start+0)%2 at page
    rw [farStart] at page
    have side : r.val%2 = d.finalEast.val%2 := by
      have farFits := d.finalEast.isLt
      have exitFits := (middle.junction exit).isLt
      simp only [r,Fin.val_rev] at page ⊢
      omega
    have endsAt : d.pos.d.gap (Fin.last a) = d.finalEast.castSucc := Fin.ext d.outerEnd
    rw [finish,farGap] at held
    change ¬ InsideTunnel (wallInterval d.layout.wallRank (middle.junction exit).succ.rev)
      (wallInterval d.layout.wallRank (outer.gap 0).rev) at leaves
    rw [Fin.rev_succ,farGap] at leaves
    let part := middle.takePrefix exit.val within
    have reaches : outer.ReachesFarEnd part d.layout.reverse :=
      ⟨exit.val,le_rfl,part.takePrefix_all ▸ route,start,finish⟩
    have count : (d.before ++ [d.last]).reverse.length ≤ exit.val :=
      (reaches.outer_length_le_ray_count reads).trans (Finset.card_le_univ _ |>.trans_eq (Fintype.card_fin _))
    have long : (d.before ++ [d.last]).length ≤ target.val-1-r.val := by
      have targetFits := target.isLt
      have exitFits := exit.isLt
      change exit.val < target.val-(border.val+1) at exitFits
      rw [List.length_reverse] at count
      omega
    have endMatch : matchedRoute.host (Fin.last (anchor.val-r.val-1)) = 0 :=
      Fin.ext (by rw [hostRead,Fin.cast_last,finish])
    have enters : d.pos.d.ContainsGap d.layout (Fin.last a) r.succ := by
      change InsideTunnel (wallInterval d.layout.wallRank r.succ)
        (wallInterval d.layout.wallRank (d.pos.d.gap (Fin.last a)))
      rwa [endsAt]
    have matched := d.match_of_far_descent_reentry before ordered anchorPage outsideAscent side leaves
      matchedPart matchedStart matchedRoute startMatch endMatch
    have afterEast : d.finalEast < r := by
      have departureAt : border.val = d.terminal.start+d.departure.edge.val := rfl
      have terminalStart := d.terminalStart
      change border.val < r.val at before
      change d.finalEast.val < r.val
      omega
    have reentryRay : (w.get r).switchWalls = true := by
      apply ray_at_between d.terminal d.terminalReads
      · exact (Nat.le_add_right _ _).trans before.le
      · rw [d.terminal_finishes_word]
        exact r.isLt
    have reachesFar : InsideTunnel (wallInterval d.layout.wallRank r.succ)
        (wallInterval d.layout.wallRank d.finalEast.castSucc) := by
      simpa only [ContainsGap,endsAt] using enters
    have staysUnderAscent : InsideTunnel (wallInterval d.layout.wallRank r.succ)
        (wallInterval d.layout.wallRank d.pos.v.castSucc) :=
      ⟨(descentInside (Fin.last a)).1.trans enters.1,enters.2.trans (descentInside (Fin.last a)).2⟩
    exact Or.inr ⟨long,d.length_of_far_terminal_return before ordered side long,side,enters,leaves,matched,
      d.far_terminal_floor_boundary afterEast side reentryRay enters floorProjection,
      (fun _ pair => ⟨pair.length_of_terminal_return before ordered side long,
        pair.ascent_reentry before reentryRay side reachesFar staysUnderAscent,
        pair.valley_shortcut afterEast side reentryRay
          (lt_of_le_of_lt (Nat.succ_le_of_lt ordered) anchor.isLt)⟩),
      d.retarget_far_terminal_reentry before ordered side anchorPage leaves outsideAscent enters
        matchedPart matchedStart matchedRoute startMatch endMatch matched,
      fun shortened => shortened.exterior_floor afterEast ordered⟩
  · rw [outerEnd] at page
    have side : r.val%2 = d.pos.v.val%2 := by
      have eastFits := d.pos.v.isLt
      have exitFits := (middle.junction exit).isLt
      simp only [r,Fin.val_rev] at page ⊢
      omega
    rw [finish,nearGap] at held
    change ¬ InsideTunnel (wallInterval d.layout.wallRank (middle.junction exit).succ.rev)
      (wallInterval d.layout.wallRank (outer.gap (Fin.last (d.before ++ [d.last]).reverse.length)).rev) at leaves
    rw [Fin.rev_succ,nearGap] at leaves
    have beginsAt : d.pos.d.gap 0 = d.pos.v.succ := Fin.ext d.pos.dBeg
    have outsideEntry : ¬ InsideTunnel (wallInterval d.layout.wallRank r.castSucc)
        (wallInterval d.layout.wallRank d.pos.v.castSucc) := by
      have ray : (w.get r).switchWalls = true := by
        apply ray_at_between d.terminal d.terminalReads r
        · exact (Nat.le_add_right _ _).trans before.le
        · rw [d.terminal_finishes_word]
          exact r.isLt
      have turn : (w.get d.pos.v).switchWalls = false := by rw [d.pos.vKind]; rfl
      have kind := d.pos.vKind
      have notEqual : d.pos.v ≠ r := by
        intro eq
        rw [← eq,turn] at ray
        contradiction
      intro insideRoof
      have eastStep := d.layout.step d.pos.v
      rw [kind] at eastStep
      have innerRoof : InsideTunnel (wallInterval d.layout.wallRank r.succ)
          (wallInterval d.layout.wallRank d.pos.v.castSucc) :=
        ⟨eastStep.1.trans held.1,held.2.trans eastStep.2⟩
      have rule := d.layout.ray_stays_in_turn_inner notEqual side.symm turn ray
        (by simpa only [turnOuter,kind,ite_true] using insideRoof)
        (by simpa only [turnOuter,kind,ite_true] using innerRoof)
      have still := rule.mpr (by simpa only [turnInner,kind,ite_true] using held)
      exact leaves (by simpa only [turnInner,kind,ite_true] using still)
    have endMatch : matchedRoute.host (Fin.last (anchor.val-r.val-1)) =
        Fin.last (d.before ++ [d.last]).reverse.length :=
      Fin.ext (by rw [hostRead,Fin.cast_last,finish])
    exact Or.inl ⟨side,by simpa only [ContainsGap,beginsAt] using held,outsideEntry,
      d.shortcut_of_near_descent_reentry before ordered anchorPage side outsideAscent outsideEntry
        matchedPart matchedStart matchedRoute startMatch endMatch outerInside⟩



/-- A later bridge either re-enters the first descent tunnel itself,
or leaves it after a preceding endpoint re-entry. -/
theorem UnmarkedAscentExteriorData.reentry_by_terminal_bridge {w : List Junction}
    (d : UnmarkedAscentExteriorData w) {k : Fin w.length}
    (later : d.terminal.junction d.departure.edge < k)
    (page : (d.terminal.junction d.departure.edge).val%2 = k.val%2)
    (bridge : d.layout.JoinsTunnelInteriors k (d.terminal.junction d.departure.edge)) :
    TerminalDescentReentryAtBridge d k := by
  let border := d.terminal.junction d.departure.edge
  have borderInFirst : d.pos.d.ContainsGap d.layout 0 border.castSucc := by
    have held := d.departure.route.contains (Fin.last d.departure.edge.val)
    have atBorder : (d.terminal.takePrefix d.departure.edge.val d.departure.edge.isLt.le).gap
        (Fin.last d.departure.edge.val) = border.castSucc := Fin.ext rfl
    rwa [d.departure.finish,atBorder] at held
  have beforeDeparture := d.departure.before_inside_ascent d.pos.vKind d.pos.dBeg
  have depRay : (w.get border).switchWalls = true := by
    rw [show border = d.terminal.junction d.departure.edge from rfl,d.terminalReads]
    cases d.ending.get d.departure.edge <;> rfl
  have away := disjoint_of_leaving_host d.layout beforeDeparture d.departure.outside
    (ray_tunnels_disjoint d.layout depRay)
  have outsideAscent {p : Fin (w.length+1)} (held : InsideTunnel (wallInterval d.layout.wallRank p)
      (wallInterval d.layout.wallRank border.succ)) :
      ¬ InsideTunnel (wallInterval d.layout.wallRank p) (wallInterval d.layout.wallRank d.pos.v.castSucc) := by
    intro inside
    have width := d.layout.ordered p
    change BelowTunnel (wallInterval d.layout.wallRank border.succ) (wallInterval d.layout.wallRank d.pos.v.castSucc) ∨
      BelowTunnel (wallInterval d.layout.wallRank d.pos.v.castSucc) (wallInterval d.layout.wallRank border.succ) at away
    rcases away with lo | hi <;>
      simp only [InsideTunnel,BelowTunnel,wallInterval,Fin.lt_def] at * <;> omega
  have side : k.val%2 = d.pos.v.val%2 := page.symm.trans d.departure.page
  rcases bridge with outward | inward
  · have bound := d.terminal_bridge_at_least_four_later later page (Or.inl outward)
    have after : border.val+1 < k.val := by
      change border.val+3 < k.val at bound
      exact (Nat.lt_add_of_pos_right (by decide : 0 < 2)).trans bound
    have hosted : d.pos.d.ContainsGap d.layout 0 k.castSucc :=
      ⟨borderInFirst.1.trans outward.1.1,outward.1.2.trans borderInFirst.2⟩
    exact Or.inr (d.descent_reentry_before after side (outsideAscent outward.2) hosted)
  · exact Or.inl ⟨⟨borderInFirst.1.trans inward.2.1,inward.2.2.trans borderInFirst.2⟩,outsideAscent inward.1⟩

end MapFolding.GluingCandidate
