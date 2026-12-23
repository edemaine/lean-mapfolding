import MapFolding.ExhaustedExteriorFloor

/-! Follow the opening rays after the earlier exterior floor is exhausted. -/

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching TunnelWallOrder RayProjection

/-- After crossing the opening turn, continue the projection along the
opening rays until it finishes or exits on an unpaired end page. -/
theorem maximal_opening_projection_of_exhausted_exterior_floor
    {w : List Junction} {first : Bool} {left floor before ending : List Ray} {last : Ray}
    {layout : TunnelWallOrder first w.get}
    (pos : ThreeTurnRayPositions w left floor [] (before ++ [last]))
    (suffix : UnmarkedFloorSuffix pos.b pos.d layout pos.e pos.u pos.v)
    {terminal : JunctionInterval w.length ending.length} {edge : Fin ending.length}
    (intervals : TerminalExteriorIntervals (word := w.get) suffix.entry terminal edge suffix.prefixRays)
    (terminalLater : pos.e.val < terminal.start)
    (departureRay : (w.get (terminal.junction edge)).switchWalls = true)
    (floorProjection : (reverseRayRun intervals.tailRays intervals.tail).RayProjection
      (reverseRayRun intervals.priorRays intervals.prior) layout.reverse)
    (short : ∀ p, floorProjection.host p ≠ 0) :
    let outer := reverseRayRun intervals.tailRays intervals.tail
    let opening := reverseRayRun left pos.a
    let initial := floorProjection.host (Fin.last intervals.priorRays.reverse.length)
    ∃ k, ∃ within : k ≤ left.reverse.length,
      ∃ route : outer.RayProjection (opening.takePrefix k within) layout.reverse,
        route.host 0 = initial ∧
        (k = left.reverse.length ∨ ∃ j : Fin left.reverse.length, j.val = k ∧
          ((route.host (Fin.last k) = 0 ∧ ¬ outer.ContainsGap layout.reverse 0 (opening.junction j).succ) ∨
           (route.host (Fin.last k) = Fin.last intervals.tailRays.reverse.length ∧
            (terminal.junction edge).rev.val%2 = (opening.junction j).val%2 ∧
            ¬ outer.ContainsGap layout.reverse (Fin.last intervals.tailRays.reverse.length) (opening.junction j).succ))) := by
  let outer := reverseRayRun intervals.tailRays intervals.tail
  let opening := reverseRayRun left pos.a
  let bound := (terminal.junction edge).rev
  let initial := floorProjection.host (Fin.last intervals.priorRays.reverse.length)
  have rays (j : Fin intervals.tailRays.reverse.length) :
      ((w.get (outer.junction j).rev).reverseTurn).switchWalls = true := by
    rw [reverseRayRun_read intervals.tailRays intervals.tail intervals.tailReads]
    cases intervals.tailRays.reverse.get j <;> rfl
  have marked : 0 < intervals.tailRays.reverse.length := by
    have := initial.isLt
    have pos : 0 < initial.val := Nat.pos_of_ne_zero fun eq =>
      short (Fin.last intervals.priorRays.reverse.length) (Fin.ext eq)
    omega
  have outerEnd : outer.start+intervals.tailRays.reverse.length = bound.val := by
    have start := intervals.tailAt
    have fit := intervals.tail.fits
    have index := (terminal.junction edge).isLt
    change w.length-(intervals.tail.start+intervals.tailRays.length)+intervals.tailRays.reverse.length = _
    simp only [bound,List.length_reverse,Fin.val_rev]
    omega
  have beginsAt : opening.start = pos.e.rev.val+1 := by
    have := pos.aEnd
    have := pos.e.isLt
    change w.length-(pos.a.start+left.length) = _
    simp only [Fin.val_rev]
    omega
  have separated : outer.start+intervals.tailRays.reverse.length ≤ opening.start := by
    rw [outerEnd,beginsAt]
    have idx := pos.e.isLt
    have cut := (terminal.junction edge).isLt
    have later : pos.e.val < (terminal.junction edge).val := by
      change pos.e.val < terminal.start+edge.val
      omega
    simp only [bound,Fin.val_rev]
    omega
  have startGap : (opening.gap 0).rev = pos.e.castSucc := by
    rw [show opening.gap 0 = _ from reverseRayRun_gap left pos.a 0,Fin.rev_rev]
    have lastGap : ((0 : Fin (left.reverse.length+1)).cast (congrArg (·+1) List.length_reverse)).rev =
        Fin.last left.length := Fin.ext (by simp)
    rw [lastGap]
    exact Fin.ext pos.aEnd
  have begins : outer.ContainsGap layout.reverse initial (opening.gap 0) := by
    change InsideTunnel (wallInterval layout.wallRank (opening.gap 0).rev)
      (wallInterval layout.wallRank (outer.gap initial).rev)
    rw [startGap]
    exact opening_inside_terminal_host_of_exhausted_exterior_floor pos suffix intervals
      terminalLater departureRay floorProjection short
  obtain ⟨k,within,route,start,full | ⟨j,atJ,far | near⟩⟩ :=
    exists_maximal_ray_projection_with_end_stops outer opening layout.reverse marked rays separated initial begins
  · exact ⟨k,within,route,start,Or.inl full⟩
  · exact ⟨k,within,route,start,Or.inr ⟨j,atJ,Or.inl ⟨far.1,far.2.2⟩⟩⟩
  · exact ⟨k,within,route,start,Or.inr ⟨j,atJ,Or.inr ⟨near.1,outerEnd ▸ near.2.1,near.2.2⟩⟩⟩

/-- When the continuation exits through an opening ray on the departure
page, the exit occupies the other departure tunnel. Since the walk
crossed the opening turn, the exit ray has the departure's label. -/
theorem opening_ray_matches_departure_of_return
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
    (j : Fin left.reverse.length) :
    let outer := reverseRayRun intervals.tailRays intervals.tail
    let opening := reverseRayRun left pos.a
    let cut := opening.junction j
    let depart := (terminal.junction edge).rev
    depart.val%2 = cut.val%2 →
    outer.ContainsGap layout.reverse (Fin.last intervals.tailRays.reverse.length) cut.castSucc →
    ¬ outer.ContainsGap layout.reverse (Fin.last intervals.tailRays.reverse.length) cut.succ →
    InsideTunnel (wallInterval layout.reverse.wallRank cut.succ) (wallInterval layout.reverse.wallRank depart.succ) ∧
      w.get cut.rev = w.get (terminal.junction edge) := by
  let prior := reverseRayRun intervals.priorRays intervals.prior
  let outer := reverseRayRun intervals.tailRays intervals.tail
  let opening := reverseRayRun left pos.a
  let turn := pos.e.rev
  let cut := opening.junction j
  let depart := (terminal.junction edge).rev
  let reverseFirst := tunnelPhase first w.get (Fin.last w.length)
  let reverseWord := fun r : Fin w.length => (w.get r.rev).reverseTurn
  dsimp only
  intro page held leaves
  change depart.val%2 = cut.val%2 at page
  change outer.ContainsGap layout.reverse (Fin.last intervals.tailRays.reverse.length) cut.castSucc at held
  change ¬ outer.ContainsGap layout.reverse (Fin.last intervals.tailRays.reverse.length) cut.succ at leaves
  obtain ⟨outerEnd,priorBeg,reversePage,_,phase⟩ := reversed_tail_boundary intervals.tail intervals.prior layout
    intervals.tailAt intervals.priorAt entryRay departureRay aligned.page aligned.inner aligned.innerPhase
  have port : outer.gap (Fin.last intervals.tailRays.reverse.length) = depart.castSucc := Fin.ext outerEnd
  have priorEnd : prior.start+intervals.priorRays.reverse.length = turn.val := by
    have fit := intervals.prior.fits
    have entryAt := suffix.entryAt
    have offset := suffix.offset
    have floorBeg := pos.bBeg
    have priorAt := intervals.priorAt
    rw [intervals.prefixRead,List.length_append,List.length_singleton] at offset
    change w.length-(intervals.prior.start+intervals.priorRays.length)+intervals.priorRays.reverse.length = _
    have := pos.e.isLt
    simp only [turn,List.length_reverse,Fin.val_rev]
    omega
  have openingBeg : opening.start = turn.val+1 := by
    have := pos.aEnd
    have := pos.e.isLt
    change w.length-(pos.a.start+left.length) = _
    simp only [turn,Fin.val_rev]
    omega
  have cutAt : cut.val = opening.start+j.val := rfl
  have turnPage : decide (intervals.priorRays.reverse.length%2 = 1) =
      decide (j.val%2 = 1) := by
    have dep : depart.val%2 = suffix.entry.rev.val%2 := reversePage
    have starts : prior.start = suffix.entry.rev.val+1 := priorBeg
    have ends : turn.val = prior.start+intervals.priorRays.reverse.length := priorEnd.symm
    have same : intervals.priorRays.reverse.length%2 = j.val%2 := by omega
    rw [same]
  have priorRays (i : Fin intervals.priorRays.reverse.length) : (reverseWord (prior.junction i)).switchWalls = true := by
    change ((w.get (prior.junction i).rev).reverseTurn).switchWalls = true
    rw [reverseRayRun_read intervals.priorRays intervals.prior intervals.priorReads]
    cases intervals.priorRays.reverse.get i <;> rfl
  have openingRays (i : Fin left.reverse.length) : (reverseWord (opening.junction i)).switchWalls = true := by
    change ((w.get (opening.junction i).rev).reverseTurn).switchWalls = true
    rw [reverseRayRun_read left pos.a pos.readA]
    cases left.reverse.get i <;> rfl
  have west : reverseWord turn = .west := by
    change (w.get pos.e.rev.rev).reverseTurn = .west
    rw [Fin.rev_rev,pos.eKind]
    rfl
  have openingPhase : tunnelPhase reverseFirst reverseWord cut.castSucc =
      tunnelPhase reverseFirst reverseWord depart.castSucc := by
    have leftGap : prior.gap (Fin.last intervals.priorRays.reverse.length) = turn.castSucc := Fin.ext priorEnd
    have rightGap : opening.gap 0 = turn.succ := Fin.ext openingBeg
    have westStep : (reverseWord turn).switchWalls = false := by rw [west]; rfl
    rw [show cut = opening.junction j from rfl,← opening.gap_castSucc,phase_along_ray_run opening openingRays,
      rightGap,tunnelPhase_succ,westStep,Bool.xor_false,← leftGap,phase_along_ray_run prior priorRays,Fin.val_last,
      Fin.val_castSucc,turnPage,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
    exact phase.trans (congrArg (tunnelPhase reverseFirst reverseWord) port)
  have different : depart ≠ cut := by
    apply Fin.ne_of_lt
    have a := pos.e.isLt
    have b := (terminal.junction edge).isLt
    have later : pos.e.val < (terminal.junction edge).val := by
      change pos.e.val < terminal.start+edge.val
      omega
    have ordered : depart.val < turn.val := by simp only [depart,turn,Fin.val_rev]; omega
    show depart.val < cut.val
    omega
  have rayKind : (reverseWord depart).switchWalls = true := by
    simpa only [reverseWord,depart,Fin.rev_rev,Junction.switchWalls_reverseTurn] using departureRay
  have near : InsideTunnel (wallInterval layout.reverse.wallRank cut.castSucc)
      (wallInterval layout.reverse.wallRank depart.castSucc) := by
    simpa only [ContainsGap,port] using held
  have away : ¬ InsideTunnel (wallInterval layout.reverse.wallRank cut.succ)
      (wallInterval layout.reverse.wallRank depart.castSucc) := by
    simpa only [ContainsGap,port] using leaves
  have across := ray_interiors_iff_of_noncrossing different page rayKind layout.reverse.ordered
    layout.reverse.laminar (layout.reverse.step depart) (layout.reverse.links _ _ different page)
  have far := (across.mp (Or.inl near)).resolve_left away
  have same : reverseWord cut = reverseWord depart := by
    have firstStep : TunnelStep (reverseWord depart) (tunnelPhase reverseFirst reverseWord depart.castSucc)
        (wallInterval layout.reverse.wallRank depart.castSucc) (wallInterval layout.reverse.wallRank depart.succ) :=
      layout.reverse.step depart
    have lastStep : TunnelStep (reverseWord cut) (tunnelPhase reverseFirst reverseWord cut.castSucc)
        (wallInterval layout.reverse.wallRank cut.castSucc) (wallInterval layout.reverse.wallRank cut.succ) :=
      layout.reverse.step cut
    rw [openingPhase] at lastStep
    have isRay := openingRays j
    have lo := layout.reverse.ordered cut.castSucc
    have hi := layout.reverse.ordered cut.succ
    generalize reverseWord cut = a at isRay lastStep ⊢
    generalize reverseWord depart = b at rayKind firstStep ⊢
    generalize tunnelPhase reverseFirst reverseWord depart.castSucc = phase at firstStep lastStep
    cases a <;> cases b <;> cases phase <;>
      simp_all only [Junction.switchWalls,TunnelStep,Bool.false_eq_true,ite_true,ite_false,
        InsideTunnel,BelowTunnel,wallInterval] <;> omega
  refine ⟨far,?_⟩
  have original := congrArg Junction.reverseTurn same
  simpa only [reverseWord,depart,Fin.rev_rev,Junction.reverseTurn_reverseTurn] using original

end MapFolding.GluingCandidate
