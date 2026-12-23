import MapFolding.ProjectedTerminalContinuation
import MapFolding.TerminalTailReturn

/-! Recover the exterior projection intervals from the floor and terminal positions. -/

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching TunnelWallOrder

/-- The ray intervals on the outside of the matched floor entry and
terminal departure. -/
structure TerminalExteriorIntervals
    {n : Nat} {word : Fin n → Junction} {ending : List Ray}
    (entry : Fin n) (terminal : JunctionInterval n ending.length) (edge : Fin ending.length)
    (floorPrefix : List Ray) where
  priorRays : List Ray
  tailRays : List Ray
  label : Ray
  prefixRead : floorPrefix = priorRays ++ [label]
  continues : ending.drop edge.val = label :: tailRays
  prior : JunctionInterval n priorRays.length
  tail : JunctionInterval n tailRays.length
  priorAt : prior.start+priorRays.length = entry.val
  tailAt : tail.start = (terminal.junction edge).val+1
  priorReads : ∀ j, word (prior.junction j) = (priorRays.get j).junction
  tailReads : ∀ j, word (tail.junction j) = (tailRays.get j).junction

/-- A ray entry determines the earlier floor and the terminal tail from
their list positions in the original word. -/
theorem terminal_exterior_intervals_of_departure
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last : Ray}
    (layout : TunnelWallOrder first w.get)
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    (terminal : JunctionInterval w.length ending.length)
    {finalEast : Fin w.length} (finalKind : w.get finalEast = .east)
    (outerEnd : pos.d.start+(before ++ [last]).length = finalEast.val)
    (terminalStart : terminal.start = finalEast.val+1)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (ending.get j).junction)
    (departure : TerminalDeparture pos.d terminal layout pos.v)
    (entryRay : (w.get suffix.entry).switchWalls = true) :
    Nonempty (TerminalExteriorIntervals (word := w.get) suffix.entry terminal departure.edge suffix.prefixRays) := by
  let label := ending.get departure.edge
  have reads := (terminal_departure_matches_floor_entry layout pos suffix terminal finalKind outerEnd
    terminalStart terminalReads departure).2 entryRay
  rw [terminalReads] at reads
  obtain ⟨priorRays,prefixRead⟩ := floor_prefix_ends_at_entry_ray pos suffix (label := label) reads
  let tailRays := ending.drop (departure.edge.val+1)
  have tailRead : ending.drop departure.edge.val = label :: tailRays :=
    List.drop_eq_getElem_cons departure.edge.isLt
  have floorRead : floor = priorRays ++ label :: suffix.rays :=
    suffix.split.symm.trans (by rw [prefixRead,List.append_assoc,List.singleton_append])
  have priorFits : priorRays.length ≤ floor.length := by
    have count := congrArg List.length floorRead
    simp only [List.length_append,List.length_cons] at count
    omega
  let prior := pos.b.takePrefix priorRays.length priorFits
  have tailLen : tailRays.length = ending.length-(departure.edge.val+1) := List.length_drop
  have tailFits : tailRays.length ≤ ending.length := by omega
  let tail := terminal.takeSuffix tailRays.length tailFits
  have priorAt : prior.start+priorRays.length = suffix.entry.val := by
    have offset := suffix.offset
    have entryAt := suffix.entryAt
    simp only [prefixRead,List.length_append,List.length_singleton] at offset
    change pos.b.start+priorRays.length = suffix.entry.val
    omega
  have tailOffset : ending.length-tailRays.length = departure.edge.val+1 := by
    have := departure.edge.isLt
    omega
  have tailAt : tail.start = (terminal.junction departure.edge).val+1 := by
    change terminal.start+(ending.length-tailRays.length) = terminal.start+departure.edge.val+1
    omega
  have priorReads (j : Fin priorRays.length) : w.get (prior.junction j) = (priorRays.get j).junction := by
    let i := j.castLE priorFits
    rw [show prior.junction j = pos.b.junction i from rfl,pos.readB]
    congr 1
    have atI : j.val < (priorRays ++ label :: suffix.rays).length := by simp; have := j.isLt; omega
    have same : floor[j.val] = (priorRays ++ label :: suffix.rays)[j.val]'atI := List.getElem_of_eq floorRead i.isLt
    exact same.trans (List.getElem_append_left j.isLt)
  have tailReads (j : Fin tailRays.length) : w.get (tail.junction j) = (tailRays.get j).junction := by
    let i : Fin ending.length := ⟨departure.edge.val+1+j.val,by have := j.isLt; omega⟩
    have same : tail.junction j = terminal.junction i := Fin.ext (by
      change terminal.start+(ending.length-tailRays.length)+j.val = terminal.start+(departure.edge.val+1+j.val)
      rw [tailOffset,Nat.add_assoc])
    rw [same,terminalReads]
    exact congrArg Ray.junction List.getElem_drop.symm
  exact ⟨⟨priorRays,tailRays,label,prefixRead,tailRead,prior,tail,priorAt,tailAt,priorReads,tailReads⟩⟩

/-- A floor traversal stopping short of the terminal endpoint either uses
all earlier floor rays or returns past the departing ray. -/
def ExteriorTerminalStops
    {n : Nat} {first : Bool} {word : Fin n → Junction} {ending : List Ray}
    (layout : TunnelWallOrder first word) {entry : Fin n}
    {terminal : JunctionInterval n ending.length} {edge : Fin ending.length} {floorPrefix : List Ray}
    (intervals : TerminalExteriorIntervals (word := word) entry terminal edge floorPrefix) : Prop :=
  let outer := reverseRayRun intervals.tailRays intervals.tail
  let middle := reverseRayRun intervals.priorRays intervals.prior
  let departure := terminal.junction edge
  (∃ route : outer.RayProjection middle layout.reverse,
    route.host 0 = Fin.last intervals.tailRays.reverse.length ∧ ∀ p, route.host p ≠ 0) ∨
  ∃ j : Fin intervals.priorRays.reverse.length,
    ∃ route : outer.RayProjection (middle.takePrefix j.val j.isLt.le) layout.reverse,
      route.host 0 = Fin.last intervals.tailRays.reverse.length ∧ (∀ p, route.host p ≠ 0) ∧
      route.host (Fin.last j.val) = Fin.last intervals.tailRays.reverse.length ∧
      ((middle.junction j).rev).val%2 = departure.val%2 ∧
      InsideTunnel (wallInterval layout.wallRank (middle.junction j).rev.castSucc)
        (wallInterval layout.wallRank departure.castSucc) ∧
      word (middle.junction j).rev ≠ word departure

/-- An aligned departure gives a maximal exterior projection without
requiring all earlier floor tunnels to stay outside the departure's inner tunnel. -/
theorem TerminalExteriorIntervals.reaches_or_stops
    {n : Nat} {first : Bool} {word : Fin n → Junction} {ending : List Ray}
    {layout : TunnelWallOrder first word} {entry : Fin n}
    {terminal : JunctionInterval n ending.length} {edge : Fin ending.length} {floorPrefix : List Ray}
    (intervals : TerminalExteriorIntervals (word := word) entry terminal edge floorPrefix)
    (aligned : TerminalDepartureAlignment layout entry (terminal.junction edge))
    (entryRay : (word entry).switchWalls = true)
    (departureRay : (word (terminal.junction edge)).switchWalls = true)
    (before : entry.val < (terminal.junction edge).val) :
    (reverseRayRun intervals.tailRays intervals.tail).ReachesFarEnd
      (reverseRayRun intervals.priorRays intervals.prior) layout.reverse ∨
      ExteriorTerminalStops layout intervals := by
  let t := reverseRayRun intervals.tailRays intervals.tail
  let p := reverseRayRun intervals.priorRays intervals.prior
  let departure := terminal.junction edge
  have endAt : t.start+intervals.tailRays.reverse.length = departure.rev.val := by
    have start : t.start = n-(intervals.tail.start+intervals.tailRays.length) := rfl
    have tailAt := intervals.tailAt
    have := intervals.tail.fits
    have := departure.isLt
    change intervals.tail.start = departure.val+1 at tailAt
    simp only [start,List.length_reverse,Fin.val_rev]
    omega
  have beginsAt : p.start = entry.rev.val+1 := by
    have start : p.start = n-(intervals.prior.start+intervals.priorRays.length) := rfl
    have priorAt := intervals.priorAt
    have := entry.isLt
    simp only [start,Fin.val_rev]
    omega
  have pZero : (p.gap 0).rev = entry.castSucc := by
    rw [show p.gap 0 = _ from reverseRayRun_gap intervals.priorRays intervals.prior 0,Fin.rev_rev]
    have index : ((0 : Fin (intervals.priorRays.reverse.length+1)).cast
        (congrArg (·+1) List.length_reverse)).rev = Fin.last intervals.priorRays.length := Fin.ext (by simp)
    rw [index]
    exact Fin.ext intervals.priorAt
  have tLast : (t.gap (Fin.last intervals.tailRays.reverse.length)).rev = departure.succ := by
    rw [show t.gap (Fin.last intervals.tailRays.reverse.length) = _ from reverseRayRun_gap intervals.tailRays intervals.tail _,
      Fin.rev_rev]
    have index : ((Fin.last intervals.tailRays.reverse.length).cast
        (congrArg (·+1) List.length_reverse)).rev = (0 : Fin (intervals.tailRays.length+1)) := Fin.ext (by simp)
    rw [index]
    exact Fin.ext intervals.tailAt
  have start : t.ContainsGap layout.reverse (Fin.last intervals.tailRays.reverse.length) (p.gap 0) := by
    change InsideTunnel (wallInterval layout.wallRank (p.gap 0).rev)
      (wallInterval layout.wallRank (t.gap (Fin.last intervals.tailRays.reverse.length)).rev)
    rw [pZero,tLast]
    exact aligned.outer
  by_cases marked : 0 < intervals.tailRays.reverse.length
  · have tailRays (j : Fin intervals.tailRays.reverse.length) :
        ((word (t.junction j).rev).reverseTurn).switchWalls = true := by
      rw [reverseRayRun_read intervals.tailRays intervals.tail intervals.tailReads j]
      cases intervals.tailRays.reverse.get j <;> rfl
    have priorRays (j : Fin intervals.priorRays.reverse.length) :
        ((word (p.junction j).rev).reverseTurn).switchWalls = true := by
      rw [reverseRayRun_read intervals.priorRays intervals.prior intervals.priorReads j]
      cases intervals.priorRays.reverse.get j <;> rfl
    have reverseOrder : departure.rev.val < p.start := by
      rw [beginsAt]
      have := departure.isLt
      have := entry.isLt
      change entry.val < departure.val at before
      simp only [Fin.val_rev]
      omega
    have startPage : p.start%2 = (departure.rev.val+1)%2 := by
      rw [beginsAt]
      have same := aligned.page
      change departure.val%2 = entry.val%2 at same
      have := departure.isLt
      have := entry.isLt
      simp only [Fin.val_rev]
      omega
    have phaseOutside : tunnelPhase first word entry.castSucc = tunnelPhase first word departure.succ := by
      have phase := aligned.innerPhase
      rw [tunnelPhase_succ,entryRay,Bool.xor_true] at phase
      rw [tunnelPhase_succ,departureRay,Bool.xor_true,← phase,Bool.not_not]
    have reversePhase :
        tunnelPhase (tunnelPhase first word (Fin.last n)) (fun j => (word j.rev).reverseTurn) (p.gap 0) =
        tunnelPhase (tunnelPhase first word (Fin.last n)) (fun j => (word j.rev).reverseTurn)
          departure.rev.castSucc := by
      rw [phase_reverse,phase_reverse,pZero,Fin.rev_castSucc,Fin.rev_rev]
      exact phaseOutside
    rcases tail_projection_reaches_or_floor_stops_at_departure t p layout.reverse marked tailRays priorRays
        endAt (by simpa only [Fin.rev_rev,Junction.switchWalls_reverseTurn] using departureRay)
        reverseOrder startPage reversePhase start with reaches | complete | ⟨j,route,begins,short,returns,page,inner,opposite⟩
    · exact Or.inl reaches
    · exact Or.inr (Or.inl complete)
    · refine Or.inr (Or.inr ⟨j,route,begins,short,returns,?_,?_,?_⟩)
      · change (p.junction j).rev.val%2 = departure.val%2
        have := (p.junction j).isLt
        have := departure.isLt
        simp only [Fin.val_rev] at page ⊢
        omega
      · simpa only [wallInterval,TunnelWallOrder.reverse,Fin.rev_succ,Fin.rev_rev] using inner
      · simpa only [Fin.rev_rev] using fun same => opposite (congrArg Junction.reverseTurn same)
  · apply Or.inl
    let route : t.RayProjection (p.takePrefix 0 (Nat.zero_le _)) layout.reverse :=
      ⟨fun _ => Fin.last intervals.tailRays.reverse.length, fun g => by
        rw [show g = 0 from Fin.ext (by have := g.isLt; omega)]
        exact start, fun j => j.elim0⟩
    refine ⟨0,Nat.zero_le _,route,rfl,?_⟩
    change Fin.last intervals.tailRays.reverse.length = 0
    apply Fin.ext
    simp only [Fin.val_last,Fin.val_zero]
    omega

/-- A nonempty exterior floor ends at a ray entry. If it is empty, the
floor enters through its opening turn. -/
theorem floor_entry_is_ray_iff_exterior_nonempty
    {w : List Junction} {first : Bool} {left floor right : List Ray}
    {layout : TunnelWallOrder first w.get}
    (pos : ThreeTurnRayPositions w left floor [] right)
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v) :
    (w.get suffix.entry).switchWalls = true ↔ suffix.prefixRays ≠ [] := by
  constructor
  · intro ray empty
    have same : suffix.entry = pos.e := by
      have offset := suffix.offset
      have enters := suffix.entryAt
      have starts := pos.bBeg
      simp only [empty,List.length_nil,Nat.add_zero] at offset
      exact Fin.ext (by omega)
    simp only [same,pos.eKind,Junction.switchWalls,Bool.false_eq_true] at ray
  · intro marked
    have enough := congrArg List.length suffix.split
    simp only [List.length_append] at enough
    have positive := List.length_pos_of_ne_nil marked
    let i : Fin floor.length := ⟨suffix.prefixRays.length-1,by omega⟩
    have same : pos.b.junction i = suffix.entry := by
      have offset := suffix.offset
      have enters := suffix.entryAt
      exact Fin.ext (by change pos.b.start+(suffix.prefixRays.length-1) = suffix.entry.val; omega)
    rw [← same,pos.readB]
    cases floor.get i <;> rfl

/-- A departure requires a ray entry on the floor. An opening turn's
nested tunnels cannot lie in the two disjoint departure tunnels. -/
theorem TerminalDeparture.exterior_nonempty
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last : Ray}
    (layout : TunnelWallOrder first w.get)
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    (terminal : JunctionInterval w.length ending.length)
    {finalEast : Fin w.length} (finalKind : w.get finalEast = .east)
    (outerEnd : pos.d.start+(before ++ [last]).length = finalEast.val)
    (terminalStart : terminal.start = finalEast.val+1)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (ending.get j).junction)
    (departure : TerminalDeparture pos.d terminal layout pos.v)
    : suffix.prefixRays ≠ [] := by
  intro empty
  have atOpen : suffix.entry = pos.e := by
    have offset := suffix.offset
    have enters := suffix.entryAt
    have starts := pos.bBeg
    simp only [empty,List.length_nil,Nat.add_zero] at offset
    exact Fin.ext (by omega)
  have opened : w.get suffix.entry = Junction.east := by rw [atOpen]; exact pos.eKind
  have turn : (w.get suffix.entry).switchWalls = false := by rw [opened]; rfl
  have openedInside := layout.turn_inner_inside _ turn
  simp only [turnInner,turnOuter,opened,ite_true] at openedInside
  have aligned := terminal_departure_aligns_floor_entry layout pos suffix terminal finalKind
    outerEnd terminalStart terminalReads departure
  have departs : (w.get (terminal.junction departure.edge)).switchWalls = true := by
    rw [terminalReads]
    cases ending.get departure.edge <;> rfl
  have disjoint := ray_tunnels_disjoint layout departs
  have inBoth : InsideTunnel (wallInterval layout.wallRank suffix.entry.succ)
      (wallInterval layout.wallRank (terminal.junction departure.edge).succ) :=
    ⟨aligned.outer.1.trans openedInside.1,openedInside.2.trans aligned.outer.2⟩
  have inner := aligned.inner
  have well := layout.ordered suffix.entry.succ
  rcases disjoint with below | above <;> simp only [InsideTunnel,BelowTunnel,wallInterval] at * <;> omega

/-- A complete exterior floor projection gives a terminal match.
Otherwise the projection stops in one of two ways. -/
theorem matched_departure_or_stops_on_exterior_floor
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last : Ray}
    (layout : TunnelWallOrder first w.get)
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    (terminal : JunctionInterval w.length ending.length)
    {finalEast : Fin w.length} (finalKind : w.get finalEast = .east)
    (outerEnd : pos.d.start+(before ++ [last]).length = finalEast.val)
    (terminalStart : terminal.start = finalEast.val+1)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (ending.get j).junction)
    (departure : TerminalDeparture pos.d terminal layout pos.v)
    (read : w = valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
      valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending) :
    MatchedTerminalDeparture w ∨
      ∃ intervals : TerminalExteriorIntervals (word := w.get) suffix.entry terminal departure.edge suffix.prefixRays,
        ExteriorTerminalStops layout intervals := by
  have exterior := TerminalDeparture.exterior_nonempty layout pos suffix terminal finalKind
    outerEnd terminalStart terminalReads departure
  have entryRay := (floor_entry_is_ray_iff_exterior_nonempty pos suffix).mpr exterior
  obtain ⟨intervals⟩ := terminal_exterior_intervals_of_departure layout pos suffix terminal finalKind
    outerEnd terminalStart terminalReads departure entryRay
  have aligned := terminal_departure_aligns_floor_entry layout pos suffix terminal finalKind
    outerEnd terminalStart terminalReads departure
  have departureRay : (w.get (terminal.junction departure.edge)).switchWalls = true := by
    rw [terminalReads]
    cases ending.get departure.edge <;> rfl
  have before : suffix.entry.val < (terminal.junction departure.edge).val := by
    change suffix.entry.val < terminal.start+departure.edge.val
    have ends := suffix.finish
    have enters := suffix.entryAt
    have floorEnd := pos.bEnd
    have ascentEnd := pos.cEnd
    have ascentBeg := pos.cBeg
    simp only [List.length_nil,Nat.add_zero] at ascentEnd
    have descentBeg := pos.dBeg
    omega
  rcases intervals.reaches_or_stops aligned entryRay departureRay before with reaches | stops
  · have fit := arrangable_of_projected_terminal_continuation layout pos suffix terminal
      finalKind outerEnd terminalStart terminalReads departure entryRay intervals.prefixRead intervals.prior
      intervals.tail intervals.priorAt intervals.tailAt intervals.priorReads intervals.tailReads reaches
    exact Or.inl (MatchedTerminalDeparture.of_matched_extension layout pos suffix terminal finalKind
      outerEnd terminalStart terminalReads departure (intervals.continues.symm ▸ fit) read)
  · exact Or.inr ⟨intervals,stops⟩

/-- A departing terminal run is accepted when the exterior floor
projection reaches its end. An unaccepted word has one of the two exterior
projection stops. -/
theorem solveWordCached_or_departure_stops_on_exterior_floor
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last : Ray}
    (layout : TunnelWallOrder first w.get)
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    (terminal : JunctionInterval w.length ending.length)
    {finalEast : Fin w.length} (finalKind : w.get finalEast = .east)
    (outerEnd : pos.d.start+(before ++ [last]).length = finalEast.val)
    (terminalStart : terminal.start = finalEast.val+1)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (ending.get j).junction)
    (departure : TerminalDeparture pos.d terminal layout pos.v)
    (read : w = valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
      valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending) :
    solveWordCached w = true ∨
      ∃ intervals : TerminalExteriorIntervals (word := w.get) suffix.entry terminal departure.edge suffix.prefixRays,
        ExteriorTerminalStops layout intervals := by
  rcases matched_departure_or_stops_on_exterior_floor layout pos suffix terminal finalKind
      outerEnd terminalStart terminalReads departure read with matched | stops
  · exact Or.inl matched.accepted
  · exact Or.inr stops

/-- A departure on the last terminal ray closes the word even when the
terminal prefix contains extra balanced gaps. -/
theorem solveWordCached_of_departure_at_last_ray
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last : Ray}
    (layout : TunnelWallOrder first w.get)
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    (terminal : JunctionInterval w.length ending.length)
    {finalEast : Fin w.length} (finalKind : w.get finalEast = .east)
    (outerEnd : pos.d.start+(before ++ [last]).length = finalEast.val)
    (terminalStart : terminal.start = finalEast.val+1)
    (terminalReads : ∀ j, w.get (terminal.junction j) = (ending.get j).junction)
    (departure : TerminalDeparture pos.d terminal layout pos.v)
    (atEnd : departure.edge.val+1 = ending.length)
    (read : w = valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
      valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels ending) :
    solveWordCached w = true := by
  rcases solveWordCached_or_departure_stops_on_exterior_floor layout pos suffix terminal finalKind
      outerEnd terminalStart terminalReads departure read with accepted | ⟨intervals,stops⟩
  · exact accepted
  · have length := congrArg List.length intervals.continues
    simp only [List.length_drop,List.length_cons] at length
    have tailEmpty : intervals.tailRays.reverse.length = 0 := by
      rw [List.length_reverse]
      omega
    have zero : Fin.last intervals.tailRays.reverse.length = 0 := Fin.ext tailEmpty
    rcases stops with ⟨route,start,short⟩ | ⟨j,route,start,short,_⟩
    · exact (short 0 (start.trans zero)).elim
    · exact (short 0 (start.trans zero)).elim

end MapFolding.GluingCandidate
