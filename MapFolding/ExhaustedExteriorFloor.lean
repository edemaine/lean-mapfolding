import MapFolding.ExteriorTerminalProjection
import MapFolding.TerminalTailPrefixMatch

/-! The terminal prefix certified when the exterior floor runs out of rays. -/

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching TunnelWallOrder

private theorem earlier_floor_start_at_opening
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last : Ray}
    {layout : TunnelWallOrder first w.get}
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    {terminal : JunctionInterval w.length ending.length}
    {edge : Fin ending.length}
    (intervals : TerminalExteriorIntervals (word := w.get) suffix.entry terminal edge suffix.prefixRays) :
    intervals.prior.start = pos.e.val+1 := by
  have location := intervals.priorAt
  have begins := suffix.entryAt
  have offset := suffix.offset
  have floorBeg := pos.bBeg
  rw [intervals.prefixRead,List.length_append,List.length_singleton] at offset
  omega

private theorem earlier_floor_reversed_end_at_opening
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last : Ray}
    {layout : TunnelWallOrder first w.get}
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    {terminal : JunctionInterval w.length ending.length}
    {edge : Fin ending.length}
    (intervals : TerminalExteriorIntervals (word := w.get) suffix.entry terminal edge suffix.prefixRays) :
    (reverseRayRun intervals.priorRays intervals.prior).start+intervals.priorRays.reverse.length =
      pos.e.rev.val := by
  have fit := intervals.prior.fits
  have index := pos.e.isLt
  have start := earlier_floor_start_at_opening pos suffix intervals
  change w.length-(intervals.prior.start+intervals.priorRays.length)+intervals.priorRays.reverse.length = _
  simp only [List.length_reverse,Fin.val_rev]
  omega

/-- The opening turn and the terminal host at the end of the floor
enclose the same floor tunnel, so one contains the other. -/
theorem opening_tunnel_at_exhausted_exterior_floor
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last : Ray}
    {layout : TunnelWallOrder first w.get}
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    {terminal : JunctionInterval w.length ending.length}
    (departure : TerminalDeparture pos.d terminal layout pos.v)
    (terminalLater : pos.e.val < terminal.start)
    (intervals : TerminalExteriorIntervals (word := w.get) suffix.entry terminal departure.edge suffix.prefixRays)
    (route : (reverseRayRun intervals.tailRays intervals.tail).RayProjection
      (reverseRayRun intervals.priorRays intervals.prior) layout.reverse) :
    let host := ((reverseRayRun intervals.tailRays intervals.tail).gap
      (route.host (Fin.last intervals.priorRays.reverse.length))).rev
    InsideTunnel (wallInterval layout.wallRank pos.e.castSucc) (wallInterval layout.wallRank host) ∨
      InsideTunnel (wallInterval layout.wallRank host) (wallInterval layout.wallRank pos.e.castSucc) := by
  let outer := reverseRayRun intervals.tailRays intervals.tail
  let middle := reverseRayRun intervals.priorRays intervals.prior
  let host := (outer.gap (route.host (Fin.last intervals.priorRays.reverse.length))).rev
  have floorStart := earlier_floor_start_at_opening pos suffix intervals
  have endGap : (middle.gap (Fin.last intervals.priorRays.reverse.length)).rev = pos.e.succ := by
    rw [show middle.gap (Fin.last intervals.priorRays.reverse.length) = _ from
      reverseRayRun_gap intervals.priorRays intervals.prior _,Fin.rev_rev]
    have zero : ((Fin.last intervals.priorRays.reverse.length).cast
        (congrArg (·+1) List.length_reverse)).rev = 0 := Fin.ext (by simp)
    rw [zero]
    exact Fin.ext (by simpa [JunctionInterval.gap] using floorStart)
  have inTerminal := route.contains (Fin.last intervals.priorRays.reverse.length)
  change InsideTunnel (wallInterval layout.wallRank (middle.gap (Fin.last intervals.priorRays.reverse.length)).rev)
    (wallInterval layout.wallRank host) at inTerminal
  rw [endGap] at inTerminal
  have inOpening := layout.step pos.e
  rw [pos.eKind] at inOpening
  have distinct : pos.e.castSucc ≠ host := by
    intro same
    have start := intervals.tailAt
    have departureGe : pos.e.val < (terminal.junction departure.edge).val := by
      change pos.e.val < terminal.start + departure.edge.val
      omega
    let i := route.host (Fin.last intervals.priorRays.reverse.length)
    have old := congrArg Fin.val same
    have hostAt : host = intervals.tail.gap
        ((i.cast (congrArg (·+1) List.length_reverse)).rev) := by
      dsimp only [host,outer,i]
      rw [reverseRayRun_gap,Fin.rev_rev]
    rw [hostAt] at old
    change pos.e.val = intervals.tail.start + _ at old
    omega
  exact LaminarTunnels.containers_comparable (layout.laminar distinct) (layout.ordered pos.e.succ).le inOpening inTerminal

/-- A west turn that starts inside a ray tunnel stays there if an
incident ray occupies the turn's folded page. The other ray tunnel is
disjoint and cannot contain the expanded tunnel. -/
private theorem west_stays_inside_ray_tunnel
    {n : Nat} {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder first word) {ray turn : Fin n}
    (rayKind : (word ray).switchWalls = true) (turnKind : word turn = .west)
    (different : ray ≠ turn) (page : ray.val%2 = turn.val%2)
    (held : InsideTunnel (wallInterval layout.wallRank turn.castSucc)
      (wallInterval layout.wallRank ray.castSucc) ∨
      InsideTunnel (wallInterval layout.wallRank turn.castSucc) (wallInterval layout.wallRank ray.succ)) :
    (InsideTunnel (wallInterval layout.wallRank turn.castSucc) (wallInterval layout.wallRank ray.castSucc) →
      InsideTunnel (wallInterval layout.wallRank turn.succ) (wallInterval layout.wallRank ray.castSucc)) ∧
    (InsideTunnel (wallInterval layout.wallRank turn.castSucc) (wallInterval layout.wallRank ray.succ) →
      InsideTunnel (wallInterval layout.wallRank turn.succ) (wallInterval layout.wallRank ray.succ)) := by
  have follows := (ray_interiors_iff_of_noncrossing different page rayKind
    layout.ordered layout.laminar (layout.step ray) (layout.links _ _ different page)).mp held
  have grows := layout.step turn
  rw [turnKind] at grows
  change InsideTunnel (wallInterval layout.wallRank turn.castSucc) (wallInterval layout.wallRank turn.succ) at grows
  have ordered := layout.ordered turn.castSucc
  have apart := ray_tunnels_disjoint layout rayKind
  constructor
  · intro before
    refine follows.resolve_right fun after => ?_
    rcases apart with lo | hi <;> simp only [InsideTunnel,BelowTunnel,wallInterval] at * <;> omega
  · intro before
    refine follows.resolve_left fun after => ?_
    rcases apart with lo | hi <;> simp only [InsideTunnel,BelowTunnel,wallInterval] at * <;> omega

/-- Both pages of the host at the opening carry a ray. At the host next
to the departure, the departure itself supplies the other page. -/
theorem opening_inside_terminal_host_of_exhausted_exterior_floor
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last : Ray}
    {layout : TunnelWallOrder first w.get}
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    {terminal : JunctionInterval w.length ending.length} {edge : Fin ending.length}
    (intervals : TerminalExteriorIntervals (word := w.get) suffix.entry terminal edge suffix.prefixRays)
    (terminalLater : pos.e.val < terminal.start)
    (departureRay : (w.get (terminal.junction edge)).switchWalls = true)
    (route : (reverseRayRun intervals.tailRays intervals.tail).RayProjection
      (reverseRayRun intervals.priorRays intervals.prior) layout.reverse)
    (short : ∀ p, route.host p ≠ 0) :
    let host := ((reverseRayRun intervals.tailRays intervals.tail).gap
      (route.host (Fin.last intervals.priorRays.reverse.length))).rev
    InsideTunnel (wallInterval layout.wallRank pos.e.castSucc) (wallInterval layout.wallRank host) := by
  let outer := reverseRayRun intervals.tailRays intervals.tail
  let middle := reverseRayRun intervals.priorRays intervals.prior
  let turn := pos.e.rev
  let depart := (terminal.junction edge).rev
  let k := intervals.tailRays.reverse.length
  let host := route.host (Fin.last intervals.priorRays.reverse.length)
  have beforeTurn : middle.gap (Fin.last intervals.priorRays.reverse.length) = turn.castSucc :=
    Fin.ext (earlier_floor_reversed_end_at_opening pos suffix intervals)
  have held := route.contains (Fin.last intervals.priorRays.reverse.length)
  change outer.ContainsGap layout.reverse host (middle.gap (Fin.last intervals.priorRays.reverse.length)) at held
  rw [beforeTurn] at held
  have west : ((w.get turn.rev).reverseTurn) = .west := by
    change (w.get pos.e.rev.rev).reverseTurn = .west
    rw [Fin.rev_rev,pos.eKind]
    rfl
  have rays (j : Fin k) : ((w.get (outer.junction j).rev).reverseTurn).switchWalls = true := by
    rw [reverseRayRun_read intervals.tailRays intervals.tail intervals.tailReads]
    cases intervals.tailRays.reverse.get j <;> rfl
  have endAt : outer.start+k = depart.val := by
    have start := intervals.tailAt
    have fit := intervals.tail.fits
    have index := (terminal.junction edge).isLt
    change w.length-(intervals.tail.start+intervals.tailRays.length)+intervals.tailRays.reverse.length = _
    simp only [depart,List.length_reverse,Fin.val_rev]
    omega
  have departBefore : depart.val < turn.val := by
    have idx := pos.e.isLt
    have cut := (terminal.junction edge).isLt
    have later : pos.e.val < (terminal.junction edge).val := by
      change pos.e.val < terminal.start+edge.val
      omega
    simp only [depart,turn,Fin.val_rev]
    omega
  have different (j : Fin k) : outer.junction j ≠ turn := by
    apply Fin.ne_of_lt
    change outer.start+j.val < turn.val
    have := j.isLt
    omega
  have move : outer.ContainsGap layout.reverse host turn.succ := by
    have positive : 0 < host.val := Nat.pos_of_ne_zero (fun eq => short _ (Fin.ext eq))
    have viaRay {other : Fin (k+1)} (adjacent : outer.AdjacentOnSide (turn.val%2) host other) :
        outer.ContainsGap layout.reverse host turn.succ := by
      obtain ⟨j,page,⟨loc,_⟩ | ⟨loc,_⟩⟩ := adjacent
      · have rel : outer.gap host = (outer.junction j).castSucc := loc ▸ outer.gap_castSucc j
        have before : InsideTunnel (wallInterval layout.reverse.wallRank turn.castSucc)
            (wallInterval layout.reverse.wallRank (outer.junction j).castSucc) := by
          simpa only [ContainsGap,rel] using held
        have after := (west_stays_inside_ray_tunnel layout.reverse (rays j) west (different j) page
          (Or.inl before)).1 before
        simpa only [ContainsGap,rel] using after
      · have rel : outer.gap host = (outer.junction j).succ := loc ▸ outer.gap_succ j
        have before : InsideTunnel (wallInterval layout.reverse.wallRank turn.castSucc)
            (wallInterval layout.reverse.wallRank (outer.junction j).succ) := by
          simpa only [ContainsGap,rel] using held
        have after := (west_stays_inside_ray_tunnel layout.reverse (rays j) west (different j) page
          (Or.inr before)).2 before
        simpa only [ContainsGap,rel] using after
    by_cases interior : host.val < k
    · obtain ⟨_,neighbor⟩ := outer.exists_adjacent_on_side_of_interior (Nat.mod_lt _ (by decide)) positive interior
      exact viaRay neighbor
    · have atEnd : host = Fin.last k := Fin.ext (by have := host.isLt; simp only [Fin.val_last]; omega)
      by_cases page : depart.val%2 = turn.val%2
      · have rel : outer.gap host = depart.castSucc := Fin.ext (by rw [atEnd]; exact endAt)
        have before : InsideTunnel (wallInterval layout.reverse.wallRank turn.castSucc)
            (wallInterval layout.reverse.wallRank depart.castSucc) := by
          simpa only [ContainsGap,rel] using held
        have isRay : ((w.get depart.rev).reverseTurn).switchWalls = true := by
          simpa only [depart,Fin.rev_rev,Junction.switchWalls_reverseTurn] using departureRay
        have after := (west_stays_inside_ray_tunnel layout.reverse isRay west (Fin.ne_of_lt departBefore) page
          (Or.inl before)).1 before
        simpa only [ContainsGap,rel] using after
      · let j : Fin k := ⟨k-1,by omega⟩
        have adjacent : outer.AdjacentOnSide (turn.val%2) host j.castSucc := by
          refine ⟨j,?_,Or.inr ⟨atEnd.trans (Fin.ext (by simp [j]; omega)),rfl⟩⟩
          change (outer.start+(k-1))%2 = turn.val%2
          omega
        exact viaRay adjacent
  change InsideTunnel (wallInterval layout.wallRank turn.succ.rev) (wallInterval layout.wallRank (outer.gap host).rev) at move
  simpa only [turn,Fin.rev_succ,Fin.rev_rev] using move

/-- An exterior projection that runs out of floor rays before reaching
the terminal end can cross the opening turn without changing host. -/
theorem project_across_opening_of_exhausted_exterior_floor
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last : Ray}
    {layout : TunnelWallOrder first w.get}
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    {terminal : JunctionInterval w.length ending.length} {edge : Fin ending.length}
    (intervals : TerminalExteriorIntervals (word := w.get) suffix.entry terminal edge suffix.prefixRays)
    (terminalLater : pos.e.val < terminal.start)
    (departureRay : (w.get (terminal.junction edge)).switchWalls = true)
    (route : (reverseRayRun intervals.tailRays intervals.tail).RayProjection
      (reverseRayRun intervals.priorRays intervals.prior) layout.reverse)
    (short : ∀ p, route.host p ≠ 0) :
    ∃ crossed : JunctionInterval w.length (intervals.priorRays.reverse.length+1),
      crossed.start = (reverseRayRun intervals.priorRays intervals.prior).start ∧
      ∃ extended : (reverseRayRun intervals.tailRays intervals.tail).RayProjection crossed layout.reverse,
        extended.host 0 = route.host 0 ∧
        extended.host (Fin.last (intervals.priorRays.reverse.length+1)) =
          route.host (Fin.last intervals.priorRays.reverse.length) := by
  have inside := opening_inside_terminal_host_of_exhausted_exterior_floor pos suffix intervals
    terminalLater departureRay route short
  let outer := reverseRayRun intervals.tailRays intervals.tail
  let middle := reverseRayRun intervals.priorRays intervals.prior
  let k := intervals.priorRays.reverse.length
  let host := route.host (Fin.last k)
  have atTurn : middle.start+k = pos.e.rev.val := earlier_floor_reversed_end_at_opening pos suffix intervals
  let crossed : JunctionInterval w.length (k+1) := ⟨middle.start,by have := pos.e.rev.isLt; omega⟩
  have beforeTurn : crossed.takePrefix k (Nat.le_succ k) = middle := rfl
  let initial : outer.RayProjection (crossed.takePrefix k (Nat.le_succ k)) layout.reverse := beforeTurn.symm ▸ route
  have nextGap : (crossed.gap (Fin.last (k+1))).rev = pos.e.castSucc := by
    have point : crossed.gap (Fin.last (k+1)) = pos.e.rev.succ := Fin.ext (by
      change middle.start+(k+1) = pos.e.rev.val+1
      omega)
    rw [point,Fin.rev_succ,Fin.rev_rev]
  have next : outer.ContainsGap layout.reverse host (crossed.gap (Fin.last (k+1))) := by
    change InsideTunnel (wallInterval layout.wallRank (crossed.gap (Fin.last (k+1))).rev)
      (wallInterval layout.wallRank (outer.gap host).rev)
    rw [nextGap]
    exact inside
  have indexed : (⟨crossed.start+k+1,by have := crossed.fits; omega⟩ : Fin (w.length+1)) =
      crossed.gap (Fin.last (k+1)) := Fin.ext (by simp [JunctionInterval.gap,Nat.add_assoc])
  obtain ⟨extended,begins,ends⟩ := append_host (middle := crossed) (by omega : k < k+1)
    initial host (Or.inl rfl) (indexed.symm ▸ next)
  have full : crossed.takePrefix (k+1) (Nat.le_refl _) = crossed := rfl
  exact ⟨crossed,rfl,full ▸ extended,begins,ends⟩

/-- If the projection uses the whole floor before reaching the end of the
terminal run, the part through the last visited host has a matched
terminal departure. At least one terminal ray lies beyond that prefix. -/
theorem matched_prefix_of_exhausted_exterior_floor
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
    (intervals : TerminalExteriorIntervals (word := w.get) suffix.entry terminal departure.edge suffix.prefixRays)
    (route : (reverseRayRun intervals.tailRays intervals.tail).RayProjection
      (reverseRayRun intervals.priorRays intervals.prior) layout.reverse)
    (start : route.host 0 = Fin.last intervals.tailRays.reverse.length)
    (short : ∀ p, route.host p ≠ 0) :
    ∃ kept rest : List Ray, ending = kept ++ rest ∧ rest ≠ [] ∧
      MatchedTerminalDeparture
        (valleyLabels left ++ [Junction.east] ++ valleyLabels floor ++ [Junction.west,Junction.east] ++
          valleyLabels (before ++ [last]) ++ [Junction.east] ++ valleyLabels kept) := by
  have entryRay : (w.get suffix.entry).switchWalls = true := by
    apply (floor_entry_is_ray_iff_exterior_nonempty pos suffix).mpr
    simp [intervals.prefixRead]
  have departureRay : (w.get (terminal.junction departure.edge)).switchWalls = true := by
    rw [terminalReads]
    cases ending.get departure.edge <;> rfl
  have aligned := terminal_departure_aligns_floor_entry layout pos suffix terminal finalKind outerEnd
    terminalStart terminalReads departure
  obtain ⟨matched,rest,tailRead,nonempty,fit⟩ := arrangable_of_reversed_tail_prefix
    intervals.tail intervals.prior layout intervals.tailReads intervals.priorReads intervals.tailAt intervals.priorAt
    entryRay departureRay aligned.page aligned.inner aligned.innerPhase route start short
  obtain ⟨window,beyond,floorRead,followedWindow,followedCopy,ascentBalance⟩ :=
    terminal_departure_has_floor_window layout pos suffix terminal finalKind outerEnd terminalStart terminalReads departure
  let followed := ending.take departure.edge.val
  let extend := intervals.label :: matched
  have followedMarked : followed ≠ [] := by
    intro empty
    have zero := congrArg List.length empty
    change (ending.take departure.edge.val).length = [].length at zero
    rw [List.length_take_of_le departure.edge.isLt.le,List.length_nil] at zero
    have atStart : (Fin.last departure.edge.val : Fin (departure.edge.val+1)) = 0 := Fin.ext zero
    have finish := departure.finish
    rw [atStart,departure.start] at finish
    have lengths := congrArg Fin.val finish
    simp only [Fin.val_last,Fin.val_zero,List.length_append,List.length_singleton] at lengths
    omega
  have reversedFloor : suffix.prefixRays.reverse = intervals.label :: intervals.priorRays.reverse := by
    simp only [intervals.prefixRead,List.reverse_append,List.reverse_singleton,List.singleton_append]
  have continuation : Arrangable 0 (balance intervals.priorRays - balance matched) extend suffix.prefixRays.reverse :=
    (congrArg (Arrangable 0 (balance intervals.priorRays - balance matched) extend) reversedFloor).mpr
      (.matchRay (gap := []) rfl fit)
  have split : ending = (followed ++ extend) ++ rest := by
    have readTail : ending.drop departure.edge.val = extend ++ rest := by
      rw [intervals.continues,tailRead]
      rfl
    rw [List.append_assoc,← readTail]
    exact (List.take_append_drop _ _).symm
  have wordFloor : suffix.prefixRays ++ (window.reverse ++ beyond) = floor :=
    (congrArg (suffix.prefixRays ++ ·) floorRead).symm.trans suffix.split
  refine ⟨followed ++ extend,rest,split,nonempty,?_⟩
  refine ⟨left,suffix.prefixRays,window,beyond,[],before ++ [last],followed,extend,
    followedMarked,by simp [extend],?_,followedWindow,followedCopy,?_,_,continuation⟩
  · simp only [wordFloor,show valleyLabels [] = [] from rfl,List.nil_append,List.cons_append,List.append_assoc]
  · exact .done (by simpa [balance] using ascentBalance)

end MapFolding.GluingCandidate
