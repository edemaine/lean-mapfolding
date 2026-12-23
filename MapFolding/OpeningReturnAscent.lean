import MapFolding.UnmarkedAscentDeparture
import MapFolding.OpeningReturnReduction

/-! The ascent confines the retained columns before the terminal departure. -/

namespace MapFolding.GluingCandidate

open JunctionInterval TunnelWallOrder RayMatching

/-- Every column from the floor entry through the terminal prefix lies
in or on the ascent's outer tunnel, which is disjoint from the tunnel
after the departure. -/
theorem terminal_departure_tunnel_excludes_ascent_columns
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last : Ray}
    {layout : TunnelWallOrder first w.get}
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    (terminal : JunctionInterval w.length ending.length)
    {finalEast : Fin w.length} (finalKind : w.get finalEast = Junction.east)
    (outerEnd : pos.d.start+(before ++ [last]).length = finalEast.val)
    (terminalStart : terminal.start = finalEast.val+1)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (ending.get j).junction)
    (departure : TerminalDeparture pos.d terminal layout pos.v) :
    ∀ p : Fin (w.length+1), suffix.entry.val+1 ≤ p.val →
      p.val ≤ (terminal.junction departure.edge).val →
      ¬ InsideTunnel (wallInterval layout.wallRank p)
        (wallInterval layout.wallRank (terminal.junction departure.edge).succ) := by
  let edge := terminal.junction departure.edge
  let roof := pos.v.castSucc
  let out := edge.succ
  let clipped := terminal.takePrefix departure.edge.val departure.edge.isLt.le
  let t := wallInterval layout.wallRank
  have adjacent : pos.u.val+1 = pos.v.val := pos.cBeg.symm.trans (by simpa using pos.cEnd)
  obtain ⟨projected⟩ := exists_unmarked_floor_projection pos.d suffix.floor layout pos.readD
    suffix.reads suffix.balanced pos.uKind pos.vKind finalKind suffix.entryAt suffix.finish
    adjacent pos.dBeg outerEnd suffix.inside suffix.outside suffix.begins
  have rays (j : Fin (before ++ [last]).length) :
      (w.get (pos.d.junction j)).switchWalls = true := by
    rw [pos.readD]
    cases (before ++ [last]).get j <;> rfl
  have descentInside := projected.hosts_inside_ascent rays pos.vKind pos.dBeg suffix.inside
  have terminalInside (p : Fin (departure.edge.val+1)) : InsideTunnel (t (clipped.gap p)) (t roof) := by
    have host := descentInside (departure.route.host p)
    have inner := departure.route.contains p
    exact ⟨host.1.trans inner.1,inner.2.trans host.2⟩
  have edgeInside : InsideTunnel (t edge.castSucc) (t roof) := terminalInside (Fin.last departure.edge.val)
  have edgeRay : (w.get edge).switchWalls = true := by
    rw [terminalReads]
    cases ending.get departure.edge <;> rfl
  have edgeApart := ray_tunnels_disjoint layout edgeRay
  have roofNe : out ≠ roof := by
    intro same
    have coords : terminal.start+departure.edge.val+1 = pos.v.val := congrArg Fin.val same
    have descentAt := pos.dBeg
    omega
  have roofApart : BelowTunnel (t out) (t roof) ∨ BelowTunnel (t roof) (t out) := by
    rcases layout.laminar roofNe with below | above | inside | encloses
    · exact Or.inl below
    · exact Or.inr above
    · exact (departure.outside inside).elim
    · exfalso
      have edgeOrdered := layout.ordered edge.castSucc
      rcases edgeApart with lo | hi <;> simp only [t,out,roof,InsideTunnel,BelowTunnel,wallInterval] at * <;> omega
  intro p lo hi held
  have ascends : p = roof ∨ InsideTunnel (t p) (t roof) := by
    by_cases floorSide : p.val ≤ pos.u.val
    · let i : Fin (suffix.rays.length+1) := ⟨p.val-suffix.floor.start,by
        have finish := suffix.finish
        have entryAt := suffix.entryAt
        omega⟩
      have same : suffix.floor.gap i = p := Fin.ext (by
        have entryAt := suffix.entryAt
        change suffix.floor.start+(p.val-suffix.floor.start) = p.val
        omega)
      exact Or.inr (same ▸ suffix.inside i)
    · by_cases atRoof : p.val ≤ pos.v.val
      · exact Or.inl (Fin.ext (by change p.val = pos.v.val; omega))
      · by_cases onDescent : p.val ≤ finalEast.val
        · let i : Fin ((before ++ [last]).length+1) := ⟨p.val-pos.d.start,by omega⟩
          have same : pos.d.gap i = p := Fin.ext (by
            have start := pos.dBeg
            change pos.d.start+(p.val-pos.d.start) = p.val
            omega)
          exact Or.inr (same ▸ descentInside i)
        · have clippedBound : p.val ≤ terminal.start+departure.edge.val := hi
          let i : Fin (departure.edge.val+1) := ⟨p.val-terminal.start,by omega⟩
          have same : clipped.gap i = p := Fin.ext (by
            change terminal.start+(p.val-terminal.start) = p.val
            omega)
          exact Or.inr (same ▸ terminalInside i)
  have width := layout.ordered p
  rcases ascends with rfl | inside <;> rcases roofApart with lo | hi <;>
    simp only [t,out,roof,edge,InsideTunnel,BelowTunnel,wallInterval] at * <;> omega

/-- A retained cut after the floor entry can touch the interior of the
departure's outer tunnel only after the departure itself. -/
theorem cut_entering_departure_tunnel_is_after_departure
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last : Ray}
    {layout : TunnelWallOrder first w.get}
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    (terminal : JunctionInterval w.length ending.length)
    {finalEast : Fin w.length} (finalKind : w.get finalEast = Junction.east)
    (outerEnd : pos.d.start+(before ++ [last]).length = finalEast.val)
    (terminalStart : terminal.start = finalEast.val+1)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (ending.get j).junction)
    (departure : TerminalDeparture pos.d terminal layout pos.v)
    {cut : Fin w.length} (afterEntry : suffix.entry < cut)
    (inside : InsideTunnel (wallInterval layout.wallRank cut.castSucc)
        (wallInterval layout.wallRank (terminal.junction departure.edge).succ) ∨
      InsideTunnel (wallInterval layout.wallRank cut.succ)
        (wallInterval layout.wallRank (terminal.junction departure.edge).succ)) :
    terminal.junction departure.edge < cut := by
  let edge := terminal.junction departure.edge
  have outside := terminal_departure_tunnel_excludes_ascent_columns pos suffix terminal finalKind outerEnd
    terminalStart terminalReads departure
  by_contra! atOrBefore
  rcases inside with before | after
  · exact outside cut.castSucc afterEntry atOrBefore before
  · rcases lt_or_eq_of_le atOrBefore with lt | eq
    · exact outside cut.succ (Nat.le_succ_of_le afterEntry) lt after
    · rw [eq] at after
      exact lt_irrefl _ after.1

/-- A balanced opening return only needs the bridge check on the opening
prefix and the rays beyond the terminal departure. -/
theorem reduce_balanced_opening_return_of_outer_rays
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last : Ray}
    {layout : TunnelWallOrder first w.get}
    (read : w = valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++
      [Junction.west,Junction.east] ++ valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending)
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    (terminal : JunctionInterval w.length ending.length)
    {finalEast : Fin w.length} (finalKind : w.get finalEast = Junction.east)
    (outerEnd : pos.d.start+(before ++ [last]).length = finalEast.val)
    (terminalStart : terminal.start = finalEast.val+1)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (ending.get j).junction)
    (departure : TerminalDeparture pos.d terminal layout pos.v)
    (intervals : TerminalExteriorIntervals (word := w.get) suffix.entry terminal departure.edge suffix.prefixRays)
    (floorProjection : (reverseRayRun intervals.tailRays intervals.tail).RayProjection
      (reverseRayRun intervals.priorRays intervals.prior) layout.reverse)
    (start : floorProjection.host 0 = Fin.last intervals.tailRays.reverse.length)
    (short : ∀ p, floorProjection.host p ≠ 0)
    (j : Fin left.reverse.length)
    (openingProjection : (reverseRayRun intervals.tailRays intervals.tail).RayProjection
      ((reverseRayRun left pos.a).takePrefix j.val j.isLt.le) layout.reverse)
    (joinHost : floorProjection.host (Fin.last intervals.priorRays.reverse.length) = openingProjection.host 0)
    (finish : openingProjection.host (Fin.last j.val) = Fin.last intervals.tailRays.reverse.length)
    (exitPage : (terminal.junction departure.edge).rev.val%2 = ((reverseRayRun left pos.a).junction j).val%2)
    (leaves : ¬ (reverseRayRun intervals.tailRays intervals.tail).ContainsGap layout.reverse
      (Fin.last intervals.tailRays.reverse.length) ((reverseRayRun left pos.a).junction j).succ)
    (equal : balance intervals.priorRays = balance (left.reverse.take j.val))
    (clearOuter : let cut := ((reverseRayRun left pos.a).junction j).rev
      ∀ k : Fin w.length, (k < cut ∨ terminal.junction departure.edge < k) →
      k.val%2 = suffix.entry.val%2 →
      ((InsideTunnel (wallInterval layout.wallRank k.castSucc) (wallInterval layout.wallRank cut.castSucc) ∧
          InsideTunnel (wallInterval layout.wallRank k.succ) (wallInterval layout.wallRank cut.succ)) ∨
        (InsideTunnel (wallInterval layout.wallRank k.castSucc) (wallInterval layout.wallRank cut.succ) ∧
          InsideTunnel (wallInterval layout.wallRank k.succ) (wallInterval layout.wallRank cut.castSucc))) →
      InsideTunnel (wallInterval layout.wallRank k.castSucc) (wallInterval layout.wallRank suffix.entry.succ) ∨
        InsideTunnel (wallInterval layout.wallRank k.succ) (wallInterval layout.wallRank suffix.entry.succ)) :
    let cut := ((reverseRayRun left pos.a).junction j).rev
    let reduced := w.take cut.val ++ Junction.east :: w.drop (suffix.entry.val+1)
    reduced.length < w.length ∧ FlatFoldable (Assignment.fromJunctions first reduced.get) ∧
      ((MatchedTerminalDeparture reduced ∨ DescentWithinFloorWindow reduced) →
        MatchedTerminalDeparture w ∨ DescentWithinFloorWindow w) ∧
      ∃ net, Arrangable 0 net (left.take cut.val).reverse suffix.rays := by
  let edge := terminal.junction departure.edge
  let exit := (reverseRayRun left pos.a).junction j
  let cut := exit.rev
  let t := wallInterval layout.wallRank
  have entryRay : (w.get suffix.entry).switchWalls = true :=
    (floor_entry_is_ray_iff_exterior_nonempty pos suffix).mpr (by simp [intervals.prefixRead])
  have departureRay : (w.get edge).switchWalls = true := by
    rw [terminalReads]
    cases ending.get departure.edge <;> rfl
  have later : pos.e.val < terminal.start := by
    have floorStart := pos.bBeg
    have floorEnd := pos.bEnd
    have ascentStart := pos.cBeg
    have ascend := pos.cEnd
    have descentStart := pos.dBeg
    omega
  have aligned := terminal_departure_aligns_floor_entry layout pos suffix terminal finalKind outerEnd
    terminalStart terminalReads departure
  have port := (reversed_tail_boundary intervals.tail intervals.prior layout intervals.tailAt intervals.priorAt
    entryRay departureRay aligned.page aligned.inner aligned.innerPhase).1
  have atPort : (reverseRayRun intervals.tailRays intervals.tail).gap
      (Fin.last intervals.tailRays.reverse.length) = edge.rev.castSucc := Fin.ext port
  have exitInside : InsideTunnel (t cut.succ) (t edge.succ) := by
    have holds := finish ▸ openingProjection.contains (Fin.last j.val)
    simp only [ContainsGap,atPort] at holds
    change InsideTunnel (t exit.castSucc.rev) (t edge.rev.castSucc.rev) at holds
    simpa only [cut,Fin.rev_castSucc,Fin.rev_rev] using holds
  apply reduce_balanced_opening_return read pos suffix intervals later
    (departure.before_inside_ascent pos.vKind pos.dBeg) entryRay departureRay aligned
    floorProjection start short j openingProjection joinHost finish exitPage leaves equal
  dsimp only
  intro k retained page bridge
  let original := k.rev
  have kept : original < cut ∨ suffix.entry < original := by
    rcases retained with before | after
    · exact Or.inr (by simpa only [original,Fin.rev_rev] using Fin.rev_lt_rev.mpr before)
    · exact Or.inl (Fin.rev_lt_rev.mpr after)
  have samePage : original.val%2 = suffix.entry.val%2 := by
    have kFits := k.isLt
    have eFits := suffix.entry.isLt
    simp only [original,Fin.val_rev] at page ⊢
    omega
  have originalBridge :
      (InsideTunnel (t original.castSucc) (t cut.castSucc) ∧ InsideTunnel (t original.succ) (t cut.succ)) ∨
      (InsideTunnel (t original.castSucc) (t cut.succ) ∧ InsideTunnel (t original.succ) (t cut.castSucc)) := by
    have revPre : k.castSucc.rev = original.succ := Fin.rev_castSucc k
    have revPost : k.succ.rev = original.castSucc := Fin.rev_succ k
    change
      (InsideTunnel (t k.castSucc.rev) (t exit.castSucc.rev) ∧ InsideTunnel (t k.succ.rev) (t exit.succ.rev)) ∨
      (InsideTunnel (t k.castSucc.rev) (t exit.succ.rev) ∧ InsideTunnel (t k.succ.rev) (t exit.castSucc.rev)) at bridge
    rw [revPre,revPost,Fin.rev_castSucc,Fin.rev_succ] at bridge
    exact bridge.imp And.symm And.symm
  have external : original < cut ∨ edge < original := by
    rcases kept with before | after
    · exact Or.inl before
    · have inside {p : Fin (w.length+1)} (h : InsideTunnel (t p) (t cut.succ)) :
          InsideTunnel (t p) (t edge.succ) := ⟨exitInside.1.trans h.1,h.2.trans exitInside.2⟩
      exact Or.inr (cut_entering_departure_tunnel_is_after_departure pos suffix terminal finalKind
        outerEnd terminalStart terminalReads departure after
        (originalBridge.elim (fun h => Or.inr (inside h.2)) (fun h => Or.inl (inside h.1))))
  have clear := clearOuter original external samePage originalBridge
  change InsideTunnel (t k.castSucc.rev) (t suffix.entry.rev.castSucc.rev) ∨
    InsideTunnel (t k.succ.rev) (t suffix.entry.rev.castSucc.rev)
  rw [Fin.rev_castSucc,Fin.rev_castSucc,Fin.rev_succ,Fin.rev_rev]
  exact clear.symm

end MapFolding.GluingCandidate
