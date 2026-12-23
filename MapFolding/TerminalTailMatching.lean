import MapFolding.TerminalDepartureFloor
import MapFolding.ValleyThreeProjection

/-! Extract matches after a terminal ray leaves the ascent. -/

namespace MapFolding.JunctionInterval

open TunnelWallOrder RayMatching RayProjection

/-- A ray bordering the last host protects that end of a backward projection
when the moving tunnels avoid the ray's other tunnel. -/
theorem exists_maximal_backward_projection_at_ray
    {n a b : Nat} {first : Bool} {word : Fin n → Junction}
    (outer : JunctionInterval n a) (middle : JunctionInterval n b)
    (layout : TunnelWallOrder first word) (marked : 0 < a)
    (outerRays : ∀ j, (word (outer.junction j)).switchWalls = true)
    {border : Fin n} (outerEnd : outer.start+a = border.val) (borderRay : (word border).switchWalls = true)
    (beforeMiddle : border.val < middle.start)
    (start : outer.ContainsGap layout (Fin.last a) (middle.gap 0))
    (avoids : ∀ p, ¬ InsideTunnel (wallInterval layout.wallRank (middle.gap p))
      (wallInterval layout.wallRank border.succ)) :
    ∃ k, ∃ within : k ≤ b, ∃ route : outer.RayProjection (middle.takePrefix k within) layout,
      route.host 0 = Fin.last a ∧
      (k = b ∨ ∃ edge : Fin b, edge.val = k ∧ route.host (Fin.last k) = 0 ∧
        (middle.junction edge).val%2 ≠ (outer.junction ⟨0,marked⟩).val%2 ∧
        ¬ outer.ContainsGap layout 0 (middle.junction edge).succ) := by
  apply exists_maximal_backward_ray_projection outer middle layout marked outerRays (by omega) start
  intro k strict route _ here page
  let j : Fin b := ⟨k,strict⟩
  let cut := middle.junction j
  have differing : border ≠ cut := by
    apply Fin.ne_of_lt
    change border.val < middle.start+k
    omega
  have together := ray_interiors_iff_of_noncrossing differing (outerEnd ▸ page) borderRay
    layout.ordered layout.laminar (layout.step border)
    (layout.links _ _ differing (outerEnd ▸ page))
  have port : outer.gap (Fin.last a) = border.castSucc := Fin.ext outerEnd
  have before : InsideTunnel (wallInterval layout.wallRank cut.castSucc)
      (wallInterval layout.wallRank border.castSucc) := by
    have held := route.contains (Fin.last k)
    change outer.ContainsGap layout (route.host (Fin.last k)) cut.castSucc at held
    simpa only [ContainsGap,here,port] using held
  have after := (together.mp (Or.inl before)).resolve_right
    (by simpa only [cut,middle.gap_succ] using avoids j.succ)
  simpa only [ContainsGap,port,cut,j] using after

/-- The entering ray exposes the first floor wall of a projected continuation.
The first crossings then match the whole terminal tail when the projection reaches its far end. -/
theorem arrangable_of_tail_projection_at_rays
    {n : Nat} {first : Bool} {word : Fin n → Junction} {outerRays middleRays : List Ray}
    (outer : JunctionInterval n outerRays.length) (middle : JunctionInterval n middleRays.length)
    (layout : TunnelWallOrder first word)
    (outerReads : ∀ j, word (outer.junction j) = (outerRays.get j).junction)
    (middleReads : ∀ j, word (middle.junction j) = (middleRays.get j).junction)
    {border entry : Fin n}
    (outerEnd : outer.start+outerRays.length = border.val) (borderRay : (word border).switchWalls = true)
    (middleBeg : middle.start = entry.val+1) (page : border.val%2 = entry.val%2)
    (entryInside : InsideTunnel (wallInterval layout.wallRank entry.castSucc)
      (wallInterval layout.wallRank border.succ))
    (phase : tunnelPhase first word (middle.gap 0) =
      tunnelPhase first word (outer.gap (Fin.last outerRays.length)))
    (reaches : outer.ReachesFarEnd middle layout) :
    Arrangable 0 (balance middleRays - balance outerRays) outerRays.reverse middleRays := by
  obtain ⟨k,within,route,start,finish⟩ := reaches
  have port : outer.gap (Fin.last outerRays.length) = border.castSucc := Fin.ext outerEnd
  have away := ray_tunnels_disjoint layout borderRay
  have outside : ∀ a, (layout.wallRank (a,entry.castSucc)).val <
        (wallInterval layout.wallRank (outer.gap (Fin.last outerRays.length))).1 ∨
      (wallInterval layout.wallRank (outer.gap (Fin.last outerRays.length))).2 <
        (layout.wallRank (a,entry.castSucc)).val := by
    intro a
    have ordered := layout.ordered entry.castSucc
    rw [port]
    cases a <;> simp only [wallInterval,InsideTunnel,BelowTunnel] at entryInside away ⊢ <;>
      rcases away with left | right <;> omega
  have exposed : route.StartWallExposedAt (Fin.last outerRays.length) := by
    intro j odd left right a
    exact start_wall_clear_of_external_entry (middle.takePrefix k within) layout middleBeg _ j odd
      (left ▸ route.contains j.castSucc) (right ▸ route.contains j.succ) (outside _) a
  obtain ⟨matchIndex,_,labels,balances⟩ := route.backward_prefix_match outerReads middleReads
    (by omega) phase start finish exposed
  simpa only [balance_reverse] using arrangable_of_equal_prefix_balances matchIndex labels balances

/-- The paired entry and departure give the boundary conditions for
matching the terminal tail and earlier floor in reverse traversal. -/
theorem reversed_tail_boundary
    {n : Nat} {first : Bool} {word : Fin n → Junction} {tailRays priorRays : List Ray}
    (tail : JunctionInterval n tailRays.length) (prior : JunctionInterval n priorRays.length)
    (layout : TunnelWallOrder first word)
    {entry departure : Fin n}
    (tailAt : tail.start = departure.val+1) (priorAt : prior.start+priorRays.length = entry.val)
    (entryRay : (word entry).switchWalls = true) (departureRay : (word departure).switchWalls = true)
    (page : departure.val%2 = entry.val%2)
    (inner : InsideTunnel (wallInterval layout.wallRank entry.succ) (wallInterval layout.wallRank departure.castSucc))
    (phase : tunnelPhase first word entry.succ = tunnelPhase first word departure.castSucc) :
    let t := reverseRayRun tailRays tail
    let p := reverseRayRun priorRays prior
    t.start+tailRays.reverse.length = departure.rev.val ∧
    p.start = entry.rev.val+1 ∧
    departure.rev.val%2 = entry.rev.val%2 ∧
    InsideTunnel (wallInterval layout.reverse.wallRank entry.rev.castSucc)
      (wallInterval layout.reverse.wallRank departure.rev.succ) ∧
    tunnelPhase (tunnelPhase first word (Fin.last n)) (fun j => (word j.rev).reverseTurn) (p.gap 0) =
      tunnelPhase (tunnelPhase first word (Fin.last n)) (fun j => (word j.rev).reverseTurn)
        (t.gap (Fin.last tailRays.reverse.length)) := by
  let t := reverseRayRun tailRays tail
  let p := reverseRayRun priorRays prior
  have facet : t.start+tailRays.reverse.length = departure.rev.val := by
    have start : t.start = n-(tail.start+tailRays.length) := rfl
    have := tail.fits
    have := departure.isLt
    simp only [start,List.length_reverse,Fin.val_rev]
    omega
  have begins : p.start = entry.rev.val+1 := by
    have start : p.start = n-(prior.start+priorRays.length) := rfl
    have := entry.isLt
    simp only [start,Fin.val_rev]
    omega
  have phaseOutside : tunnelPhase first word entry.castSucc = tunnelPhase first word departure.succ := by
    rw [tunnelPhase_succ,entryRay,Bool.xor_true] at phase
    rw [tunnelPhase_succ,departureRay,Bool.xor_true,← phase,Bool.not_not]
  have priorStart : (p.gap 0).rev = entry.castSucc := by
    rw [show p.gap 0 = _ from reverseRayRun_gap priorRays prior 0,Fin.rev_rev]
    have index : ((0 : Fin (priorRays.reverse.length+1)).cast (congrArg (·+1) List.length_reverse)).rev =
        Fin.last priorRays.length := Fin.ext (by simp)
    rw [index]
    exact Fin.ext priorAt
  have tailEnd : (t.gap (Fin.last tailRays.reverse.length)).rev = departure.succ := by
    rw [show t.gap (Fin.last tailRays.reverse.length) = _ from reverseRayRun_gap tailRays tail _,Fin.rev_rev]
    have index : ((Fin.last tailRays.reverse.length).cast (congrArg (·+1) List.length_reverse)).rev =
        (0 : Fin (tailRays.length+1)) := Fin.ext (by simp)
    rw [index]
    exact Fin.ext tailAt
  have reversalPhase :
      tunnelPhase (tunnelPhase first word (Fin.last n)) (fun j => (word j.rev).reverseTurn) (p.gap 0) =
      tunnelPhase (tunnelPhase first word (Fin.last n)) (fun j => (word j.rev).reverseTurn)
        (t.gap (Fin.last tailRays.reverse.length)) := by
    rw [phase_reverse,phase_reverse,priorStart,tailEnd]
    exact phaseOutside
  have insideReversed : InsideTunnel (wallInterval layout.reverse.wallRank entry.rev.castSucc)
      (wallInterval layout.reverse.wallRank departure.rev.succ) := by
    simpa only [wallInterval,TunnelWallOrder.reverse,Fin.rev_castSucc,Fin.rev_succ,Fin.rev_rev] using inner
  have reversePage : departure.rev.val%2 = entry.rev.val%2 := by
    have := departure.isLt
    have := entry.isLt
    simp only [Fin.val_rev]
    omega
  exact ⟨facet,begins,reversePage,insideReversed,reversalPhase⟩

/-- Read a projected terminal tail and the earlier floor in their
outward directions. The phase equality and the inner nesting come from
the paired floor entry and terminal departure rays. -/
theorem arrangable_of_reversed_tail_projection
    {n : Nat} {first : Bool} {word : Fin n → Junction} {tailRays priorRays : List Ray}
    (tail : JunctionInterval n tailRays.length) (prior : JunctionInterval n priorRays.length)
    (layout : TunnelWallOrder first word)
    (tailReads : ∀ j, word (tail.junction j) = (tailRays.get j).junction)
    (priorReads : ∀ j, word (prior.junction j) = (priorRays.get j).junction)
    {entry departure : Fin n}
    (tailAt : tail.start = departure.val+1) (priorAt : prior.start+priorRays.length = entry.val)
    (entryRay : (word entry).switchWalls = true) (departureRay : (word departure).switchWalls = true)
    (page : departure.val%2 = entry.val%2)
    (inner : InsideTunnel (wallInterval layout.wallRank entry.succ) (wallInterval layout.wallRank departure.castSucc))
    (phase : tunnelPhase first word entry.succ = tunnelPhase first word departure.castSucc)
    (reaches : (reverseRayRun tailRays tail).ReachesFarEnd (reverseRayRun priorRays prior) layout.reverse) :
    Arrangable 0 (balance priorRays - balance tailRays) tailRays priorRays.reverse := by
  obtain ⟨facet,begins,reversePage,insideReversed,reversalPhase⟩ :=
    reversed_tail_boundary tail prior layout tailAt priorAt entryRay departureRay page inner phase
  have reversedRay : ((word departure.rev.rev).reverseTurn).switchWalls = true := by
    simpa only [Fin.rev_rev,Junction.switchWalls_reverseTurn] using departureRay
  let t := reverseRayRun tailRays tail
  let p := reverseRayRun priorRays prior
  have fit := arrangable_of_tail_projection_at_rays t p layout.reverse
    (reverseRayRun_read tailRays tail tailReads) (reverseRayRun_read priorRays prior priorReads)
    facet reversedRay begins reversePage insideReversed reversalPhase reaches
  simpa only [balance_reverse,List.reverse_reverse] using fit

/-- If some floor tunnel can be hosted only by the terminal end, the
maximal projection reaches that end before it leaves the terminal run. -/
theorem reaches_far_end_of_unique_far_host_at_ray
    {n a b : Nat} {first : Bool} {word : Fin n → Junction}
    (outer : JunctionInterval n a) (middle : JunctionInterval n b)
    (layout : TunnelWallOrder first word) (marked : 0 < a)
    (outerRays : ∀ j, (word (outer.junction j)).switchWalls = true)
    {border : Fin n} (outerEnd : outer.start+a = border.val) (borderRay : (word border).switchWalls = true)
    (beforeMiddle : border.val < middle.start)
    (start : outer.ContainsGap layout (Fin.last a) (middle.gap 0))
    (avoids : ∀ p, ¬ InsideTunnel (wallInterval layout.wallRank (middle.gap p))
      (wallInterval layout.wallRank border.succ))
    (forces : ∃ p, ∀ q, outer.ContainsGap layout q (middle.gap p) → q = 0) :
    outer.ReachesFarEnd middle layout := by
  obtain ⟨k,within,route,begins,full | ⟨_,_,finish,_,_⟩⟩ :=
    exists_maximal_backward_projection_at_ray outer middle layout marked outerRays
      outerEnd borderRay beforeMiddle start avoids
  · subst k
    obtain ⟨p,unique⟩ := forces
    have finish := unique (route.host p) (route.contains p)
    let reach := route.takePrefix p.val (Nat.le_of_lt_succ p.isLt)
    refine ⟨p.val,(Nat.le_of_lt_succ p.isLt),reach,begins,?_⟩
    change route.host ((Fin.last p.val).castLE _) = 0
    simpa only [show (Fin.last p.val).castLE (Nat.succ_le_succ (Nat.le_of_lt_succ p.isLt)) = p from Fin.ext rfl]
      using finish
  · exact ⟨k,within,route,begins,finish⟩

end MapFolding.JunctionInterval
