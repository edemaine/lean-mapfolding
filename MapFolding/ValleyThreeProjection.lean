import MapFolding.ValleyProjectionBalance

/-! Project the floor of a three-turn valley into its central ascent. -/

namespace MapFolding.JunctionInterval

open StackAssembly TunnelForest TunnelWallOrder

variable {n leftLength floorLength ascentLength : Nat}
variable {first : Bool} {word : Fin n → Junction}

/-- The last `k` junctions of an interval. -/
def takeSuffix (interval : JunctionInterval n floorLength) (k : Nat)
    (within : k ≤ floorLength) : JunctionInterval n k :=
  ⟨interval.start+(floorLength-k),by have := interval.fits; omega⟩

theorem takeSuffix_reversed (interval : JunctionInterval n floorLength)
    (k : Nat) (within : k ≤ floorLength) :
    (interval.takeSuffix k within).reversed = interval.reversed.takePrefix k within := by
  cases interval
  simp only [takeSuffix,reversed,takePrefix,JunctionInterval.mk.injEq]
  omega

/-- Restrict a projection to the last part of its projected run. -/
def RayProjection.takeSuffix {aLength bLength : Nat}
    {outer : JunctionInterval n aLength} {middle : JunctionInterval n bLength}
    {layout : TunnelWallOrder first word} (route : outer.RayProjection middle layout)
    (k : Nat) (within : k ≤ bLength) : outer.RayProjection (middle.takeSuffix k within) layout where
  host p := route.host ⟨bLength - k + p.val, by have := p.isLt; omega⟩
  contains p := by
    have held := route.contains ⟨bLength - k + p.val, by have := p.isLt; omega⟩
    have same : middle.gap ⟨bLength - k + p.val, by have := p.isLt; omega⟩ =
        (middle.takeSuffix k within).gap p := Fin.ext (Nat.add_assoc _ _ _).symm
    rwa [same] at held
  follows j := by
    let cut : Fin bLength := ⟨bLength - k + j.val, by have := j.isLt; omega⟩
    have sameCut : middle.junction cut = (middle.takeSuffix k within).junction j :=
      Fin.ext (Nat.add_assoc _ _ _).symm
    have step := route.follows cut
    rw [sameCut] at step
    exact step

/-- A first crossing in a run is still first in any suffix containing it. -/
theorem RayProjection.FirstCrossing.takeSuffix
    {aLength bLength : Nat} {outer : JunctionInterval n aLength} {middle : JunctionInterval n bLength}
    {layout : TunnelWallOrder first word} {route : outer.RayProjection middle layout} {i : Fin aLength}
    (hit : route.FirstCrossing i) {k : Nat} (within : k ≤ bLength) (after : bLength - k ≤ hit.cut.val) :
    ∃ hitSuffix : (route.takeSuffix k within).FirstCrossing i,
      bLength - k + hitSuffix.cut.val = hit.cut.val := by
  let cut : Fin k := ⟨hit.cut.val - (bLength - k), by have := hit.cut.isLt; omega⟩
  have val : bLength - k + cut.val = hit.cut.val := by
    change bLength - k + (hit.cut.val - (bLength - k)) = hit.cut.val
    omega
  have source : (⟨bLength - k + cut.castSucc.val, by have := cut.isLt; omega⟩ : Fin (bLength + 1)) =
      hit.cut.castSucc := Fin.ext val
  have target : (⟨bLength - k + cut.succ.val, by have := cut.isLt; omega⟩ : Fin (bLength + 1)) =
      hit.cut.succ := Fin.ext (by change bLength - k + (cut.val + 1) = hit.cut.val + 1; omega)
  have atJ : (middle.takeSuffix k within).junction cut = middle.junction hit.cut := Fin.ext (by
    change middle.start + (bLength - k) + cut.val = middle.start + hit.cut.val
    omega)
  refine ⟨⟨cut, ?_, ?_, ?_, by rw [atJ]; exact hit.side⟩, val⟩
  · intro p prior
    change i.val < (route.host ⟨bLength - k + p.val, by have := p.isLt; omega⟩).val
    apply hit.above
    change bLength - k + p.val ≤ hit.cut.val
    omega
  · simpa only [RayProjection.takeSuffix, source] using hit.source
  · simpa only [RayProjection.takeSuffix, target] using hit.target

/-- The source wall of a ray entering a tunnel from outside also lies
outside that tunnel. -/
theorem external_wall_of_ray_entry
    (layout : TunnelWallOrder first word) (j : Fin n) (ray : (word j).switchWalls = true)
    {ceiling : Fin (n+1)}
    (entry : InsideTunnel (wallInterval layout.wallRank j.succ) (wallInterval layout.wallRank ceiling))
    (outside : ¬ InsideTunnel (wallInterval layout.wallRank j.castSucc) (wallInterval layout.wallRank ceiling))
    (a : Bool) :
    (layout.wallRank (a,j.castSucc)).val < (wallInterval layout.wallRank ceiling).1 ∨
      (wallInterval layout.wallRank ceiling).2 < (layout.wallRank (a,j.castSucc)).val := by
  let t := wallInterval layout.wallRank
  have disjoint : BelowTunnel (t j.castSucc) (t j.succ) ∨ BelowTunnel (t j.succ) (t j.castSucc) := by
    have step := layout.step j
    generalize word j = kind at step ray
    generalize tunnelPhase first word j.castSucc = phase at step
    cases kind <;> cases phase <;> simp_all [t,Junction.switchWalls,TunnelStep]
  have good := layout.ordered j.castSucc
  change (t j.castSucc).1 < (t j.castSucc).2 at good
  have diff : j.castSucc ≠ ceiling := by
    intro eq
    rw [← eq] at entry
    have valid := layout.ordered j.succ
    change (t j.succ).1 < (t j.succ).2 at valid
    change InsideTunnel (t j.succ) (t j.castSucc) at entry
    simp only [InsideTunnel,BelowTunnel] at entry disjoint
    rcases disjoint with low | high <;> omega
  rcases layout.laminar diff with low | high | within | wraps
  · cases a
    · exact Or.inl (good.trans low)
    · exact Or.inl low
  · cases a
    · exact Or.inr high
    · exact Or.inr (high.trans good)
  · exact (outside within).elim
  · change InsideTunnel (t ceiling) (t j.castSucc) at wraps
    change InsideTunnel (t j.succ) (t ceiling) at entry
    have side := layout.ordered j.succ
    change (t j.succ).1 < (t j.succ).2 at side
    simp only [InsideTunnel,BelowTunnel] at wraps entry disjoint
    rcases disjoint with low | high <;> omega

/-- A projection of the floor under the last east turn of a three-turn valley. -/
abbrev NestedValleyEntry (floor : JunctionInterval n floorLength) (ascent : JunctionInterval n ascentLength)
    (layout : TunnelWallOrder first word) (finalEast : Fin n) : Prop :=
  ∃ k, ∃ within : k ≤ floorLength,
    ∃ route : ascent.RayProjection (floor.takeSuffix k within) layout,
      route.host 0 = Fin.last ascentLength ∧ route.host (Fin.last k) = 0 ∧
      ∃ entry : Fin n,
        (floor.takeSuffix k within).start = entry.val+1 ∧ entry.val%2 = finalEast.val%2 ∧
        InsideTunnel (wallInterval layout.wallRank entry.succ)
          (wallInterval layout.wallRank finalEast.succ) ∧
        ((layout.wallRank ((word entry).switchWalls,entry.castSucc)).val <
            (wallInterval layout.wallRank finalEast.castSucc).1 ∨
          (wallInterval layout.wallRank finalEast.castSucc).2 <
            (layout.wallRank ((word entry).switchWalls,entry.castSucc)).val)

/-- The ascent either gives a nested entry immediately or projects over the
whole floor. In the latter case containment at the opening east turn
also gives a nested entry. -/
theorem nested_entry_or_full_ascent_projection
    (floor : JunctionInterval n floorLength) (ascent : JunctionInterval n ascentLength)
    (layout : TunnelWallOrder first word)
    (marked : 0 < ascentLength)
    (floorRays : ∀ j, (word (floor.junction j)).switchWalls = true)
    (ascentRays : ∀ j, (word (ascent.junction j)).switchWalls = true)
    {east west finalEast : Fin n} (eastKind : word east = .east) (westKind : word west = .west)
    (lastKind : word finalEast = .east)
    (floorStart : floor.start = east.val+1) (floorEnd : floor.start+floorLength = west.val)
    (ascentStart : ascent.start = west.val+1) (ascentEnd : ascent.start+ascentLength = finalEast.val) :
    NestedValleyEntry floor ascent layout finalEast ∨
      ∃ route : ascent.RayProjection floor layout, route.host (Fin.last floorLength) = 0 ∧
        (InsideTunnel (wallInterval layout.wallRank (ascent.gap (route.host 0)))
          (wallInterval layout.wallRank east.castSucc) → NestedValleyEntry floor ascent layout finalEast) := by
  let rw := fun j : Fin n => (word j.rev).reverseTurn
  have revEast : rw west.rev = .east := by simp [rw,westKind,Junction.reverseTurn]
  have revWest : rw east.rev = .west := by simp [rw,eastKind,Junction.reverseTurn]
  have ascentRevEnd : ascent.reversed.start+ascentLength = west.rev.val := by
    have fit := ascent.fits
    simp only [reversed,Fin.val_rev]
    omega
  have floorRevStart : floor.reversed.start = west.rev.val+1 := by
    have bound := west.isLt
    simp only [reversed,Fin.val_rev]
    omega
  have floorRevEnd : floor.reversed.start+floorLength = east.rev.val := by
    have bound := west.isLt
    simp only [reversed,Fin.val_rev]
    omega
  have cRays (j : Fin ascentLength) : (rw (ascent.reversed.junction j)).switchWalls = true := by
    simpa only [rw,reversed_junction,Fin.rev_rev,Junction.switchWalls_reverseTurn] using ascentRays j.rev
  have bRays (j : Fin floorLength) : (rw (floor.reversed.junction j)).switchWalls = true := by
    simpa only [rw,reversed_junction,Fin.rev_rev,Junction.switchWalls_reverseTurn] using floorRays j.rev
  have finalOuter : ascent.gap (Fin.last ascentLength) = finalEast.castSucc := Fin.ext ascentEnd
  have eastTurn : (word east).switchWalls = false := by rw [eastKind]; rfl
  have lastTurn : (word finalEast).switchWalls = false := by rw [lastKind]; rfl
  have eastBefore : east.val < finalEast.val := by omega
  have eNe : east ≠ finalEast := fun eq => eastBefore.ne (congrArg Fin.val eq)
  obtain ⟨k,within,route,starts,ends⟩ := exists_maximal_projection_from_east ascent.reversed
    floor.reversed layout.reverse marked cRays bRays revEast ascentRevEnd floorRevStart
  rcases ends with full | ⟨exit,when,atFar,page,outside⟩
  · subst k
    change ascent.reversed.RayProjection floor.reversed layout.reverse at route
    let restored := route.unreverse
    have atWest : restored.host (Fin.last floorLength) = 0 := by
      change (route.host (Fin.last floorLength).rev).rev = 0
      rw [Fin.rev_last,starts,Fin.rev_last]
    refine Or.inr ⟨restored, atWest, ?_⟩
    intro ascentInside
    have revNested : InsideTunnel
        (wallInterval layout.reverse.wallRank (ascent.reversed.gap (route.host (Fin.last floorLength))))
        (wallInterval layout.reverse.wallRank east.rev.succ) := by
      have restoredStart : restored.host 0 = (route.host (Fin.last floorLength)).rev := by
        change (route.host (0 : Fin (floorLength+1)).rev).rev = _
        rw [Fin.rev_zero]
      simpa only [wallInterval,TunnelWallOrder.reverse,reversed_gap,Fin.rev_rev,Fin.rev_succ,
        restoredStart] using ascentInside
    have reached : route.host (Fin.last floorLength) = 0 := by
      by_contra unfinished
      exact route.cannot_finish_inside_west_outer cRays bRays ascentRevEnd floorRevStart floorRevEnd revEast
        revWest starts unfinished revNested
    have restoredLast : restored.host 0 = Fin.last ascentLength := by
      change (route.host (0 : Fin (floorLength+1)).rev).rev = _
      rw [Fin.rev_zero,reached,Fin.rev_zero]
    have aContains : InsideTunnel (wallInterval layout.wallRank finalEast.castSucc)
        (wallInterval layout.wallRank east.castSucc) := by
      simpa only [restoredLast,finalOuter] using ascentInside
    have floorFirst : floor.gap 0 = east.succ := Fin.ext (by simpa only [gap,Fin.val_zero,Nat.add_zero,Fin.val_succ] using floorStart)
    have bInC : InsideTunnel (wallInterval layout.wallRank east.succ)
        (wallInterval layout.wallRank finalEast.castSucc) := by
      simpa only [ContainsGap,restoredLast,finalOuter,floorFirst] using restored.contains 0
    let lastRay : Fin ascentLength := ⟨ascentLength-1,by omega⟩
    have atRay : (ascent.junction lastRay).succ = finalEast.castSucc := Fin.ext (by
      change ascent.start+(ascentLength-1)+1 = finalEast.val
      omega)
    have rayBefore : (ascent.junction lastRay).val+1 = finalEast.val := congrArg Fin.val atRay
    have different : ascent.junction lastRay ≠ east := by
      intro eq
      have v := congrArg Fin.val eq
      change ascent.start+(ascentLength-1) = east.val at v
      omega
    have notPage : (ascent.junction lastRay).val%2 ≠ east.val%2 := by
      intro page
      have cut := layout.same_side_ray_turn_force_inside different page (ascentRays lastRay) eastTurn
        (Or.inr atRay.symm) (g := finalEast.castSucc)
      simp only [turnInner,turnOuter,eastKind,ite_true] at cut
      exact (Nat.lt_asymm (cut bInC).1 aContains.1)
    have page : east.val%2 = finalEast.val%2 := by omega
    have together := layout.same_side_turns_force_inside eNe page eastTurn lastTurn
    simp only [turnInner,turnOuter,eastKind,lastKind,ite_true] at together
    have whole : floor.takeSuffix floorLength le_rfl = floor := by
      cases floor
      simp [takeSuffix]
    have outerWall : (layout.wallRank ((word east).switchWalls,east.castSucc)).val <
        (wallInterval layout.wallRank finalEast.castSucc).1 := by
      rw [eastTurn]
      exact aContains.1
    refine ⟨floorLength,le_rfl,?_⟩
    rw [whole]
    exact ⟨restored,restoredLast,atWest,east,floorStart,page,together aContains bInC,Or.inl outerWall⟩
  · let p : Fin (floorLength+1) := ⟨floorLength-k,by omega⟩
    let j := floor.junction exit.rev
    have revJ : floor.reversed.junction exit = j.rev := floor.reversed_junction exit
    have atP : (floor.reversed.takePrefix k within).gap (Fin.last k) = (floor.gap p).rev := by
      apply Fin.ext
      have f := floor.fits
      simp only [takePrefix,reversed,gap,Fin.val_last,Fin.val_rev,p]
      omega
    have firstP : floor.gap p = j.succ := Fin.ext (by
      change floor.start+(floorLength-k) = floor.start+exit.rev.val+1
      rw [Fin.val_rev,when]
      have bound := exit.isLt
      rw [when] at bound
      omega)
    have inC := route.contains (Fin.last k)
    rw [atFar] at inC
    simp only [ContainsGap,atP,reversed_gap,Fin.rev_zero,finalOuter,TunnelWallOrder.reverse,
      wallInterval,Fin.rev_rev] at inC
    have outC : ¬ InsideTunnel (wallInterval layout.wallRank j.castSucc)
        (wallInterval layout.wallRank finalEast.castSucc) := by
      simpa only [ContainsGap,revJ,reversed_gap,Fin.rev_zero,finalOuter,TunnelWallOrder.reverse,
        wallInterval,Fin.rev_succ,Fin.rev_rev] using outside
    let lastRay : Fin ascentLength := ⟨ascentLength-1,by omega⟩
    have zeroRev : (⟨0,marked⟩ : Fin ascentLength).rev = lastRay := rfl
    rw [revJ,reversed_junction,zeroRev,Fin.val_rev,Fin.val_rev] at page
    have atRay : (ascent.junction lastRay).val+1 = finalEast.val := by
      change ascent.start+(ascentLength-1)+1 = finalEast.val
      omega
    have side : finalEast.val%2 = j.val%2 := by
      have jBound := j.isLt
      have lastBound := (ascent.junction lastRay).isLt
      omega
    have ray : (word j).switchWalls = true := floorRays exit.rev
    have different : finalEast ≠ j := by
      intro same
      have v := congrArg Fin.val same
      change finalEast.val = floor.start+exit.rev.val at v
      have := exit.rev.isLt
      omega
    have bands := TunnelForest.turn_ray_regions layout different side lastTurn ray
    simp only [turnInner,turnOuter,lastKind,ite_true] at bands
    have enters : InsideTunnel (wallInterval layout.wallRank j.succ) (wallInterval layout.wallRank finalEast.succ) := by
      rcases bands with direct | between
      · exact direct.2.resolve_left (fun bad => bad (firstP ▸ inC))
      · exact (outC between.1).elim
    let lift {a b : JunctionInterval n k} (eq : a = b)
        (r : ascent.reversed.RayProjection b layout.reverse) :
        ascent.reversed.RayProjection a layout.reverse := eq ▸ r
    have preservesHost {a b : JunctionInterval n k} (eq : a = b)
        (r : ascent.reversed.RayProjection b layout.reverse) : (lift eq r).host = r.host := by
      cases eq
      rfl
    let forwardRoute := lift (takeSuffix_reversed floor k within) route
    have forwardHosts : forwardRoute.host = route.host := preservesHost (takeSuffix_reversed floor k within) route
    let restored := forwardRoute.unreverse
    have startsAtEnd : restored.host 0 = Fin.last ascentLength := by
      change (forwardRoute.host (0 : Fin (k+1)).rev).rev = _
      rw [forwardHosts,Fin.rev_zero,atFar,Fin.rev_zero]
    have endsAtStart : restored.host (Fin.last k) = 0 := by
      change (forwardRoute.host (Fin.last k).rev).rev = _
      rw [forwardHosts,Fin.rev_last,starts,Fin.rev_last]
    have value := congrArg Fin.val firstP
    change floor.start+(floorLength-k) = j.val+1 at value
    refine Or.inl ⟨k,within,restored,startsAtEnd,endsAtStart,j,value,side.symm,enters,?_⟩
    exact external_wall_of_ray_entry layout j ray (firstP ▸ inC) outC _

/-- If the floor does not reach the left arm, its reverse projection
reaches the far end of the ascent. At that end the matching floor gap
enters the final descent on the page of its attaching east turn. -/
theorem three_turn_valley_nested_entry
    (left : JunctionInterval n leftLength) (floor : JunctionInterval n floorLength)
    (ascent : JunctionInterval n ascentLength) (layout : TunnelWallOrder first word)
    (marked : 0 < ascentLength)
    (leftRays : ∀ j, (word (left.junction j)).switchWalls = true)
    (floorRays : ∀ j, (word (floor.junction j)).switchWalls = true)
    (ascentRays : ∀ j, (word (ascent.junction j)).switchWalls = true)
    {east west finalEast : Fin n} (eastKind : word east = .east) (westKind : word west = .west)
    (lastKind : word finalEast = .east)
    (leftEnd : left.start+leftLength = east.val) (floorStart : floor.start = east.val+1)
    (floorEnd : floor.start+floorLength = west.val) (ascentStart : ascent.start = west.val+1)
    (ascentEnd : ascent.start+ascentLength = finalEast.val) :
    left.ReachesFarEnd floor layout ∨
      NestedValleyEntry floor ascent layout finalEast := by
  rcases valley_reaches_far_end left floor ascent layout leftRays floorRays ascentRays eastKind westKind
    leftEnd floorStart floorEnd ascentStart with found | rightRoute
  · exact Or.inl found
  rcases nested_entry_or_full_ascent_projection floor ascent layout marked floorRays ascentRays
    eastKind westKind lastKind floorStart floorEnd ascentStart ascentEnd with nested | ⟨restored, atWest, nested⟩
  · exact Or.inr nested
  obtain ⟨m,hm,other,otherStart,otherFinish⟩ := left.exists_prefix_projection_from_east floor layout
    leftRays floorRays eastKind leftEnd floorStart
  by_cases far : other.host (Fin.last m) = 0
  · exact Or.inl ⟨m,hm,other,otherStart,far⟩
  have all := otherFinish.resolve_left far
  subst m
  change left.RayProjection floor layout at other
  have gapNe (p : Fin (leftLength+1)) (q : Fin (ascentLength+1)) : left.gap p ≠ ascent.gap q := by
    intro eq
    have val := congrArg Fin.val eq
    change left.start+p.val = ascent.start+q.val at val
    have := p.isLt
    omega
  have cutNe (p : Fin leftLength) (q : Fin ascentLength) : left.junction p ≠ ascent.junction q := by
    intro eq
    exact gapNe p.castSucc q.castSucc (by simp only [gap_castSucc,eq])
  have choices := LaminarTunnels.containers_comparable (layout.laminar (gapNe (other.host 0) (restored.host 0)))
    (layout.ordered (floor.gap 0)).le (other.contains 0) (restored.contains 0)
  have ascentInside := choices.resolve_left (fun leftInside => by
    have track := other.nesting_of_start restored leftRays ascentRays cutNe gapNe leftInside (Fin.last floorLength)
    have westGap : ascent.gap 0 = west.succ := Fin.ext (by
      change ascent.start+0 = west.val+1
      simpa only [Nat.add_zero] using ascentStart)
    exact other.cannot_finish_inside_west_outer leftRays floorRays leftEnd floorStart floorEnd eastKind westKind
      otherStart far (by simpa only [ContainsGap,atWest,westGap] using track))
  have eastGap : left.gap (Fin.last leftLength) = east.castSucc := Fin.ext leftEnd
  exact Or.inr (nested (by simpa only [ContainsGap,otherStart,eastGap] using ascentInside))

/-- Full projections from opposite ends of a floor are nested. The inner
projection gives whichever continuation is available when its first tunnel
is contained in the opposite turn. -/
theorem resolve_opposite_floor_projections
    (left : JunctionInterval n leftLength) (floor : JunctionInterval n floorLength)
    (ascent : JunctionInterval n ascentLength) (layout : TunnelWallOrder first word)
    (leftRays : ∀ j, (word (left.junction j)).switchWalls = true)
    (ascentRays : ∀ j, (word (ascent.junction j)).switchWalls = true)
    {east west : Fin n} (leftEnd : left.start + leftLength = east.val)
    (floorStart : floor.start = east.val + 1) (floorEnd : floor.start + floorLength = west.val)
    (ascentStart : ascent.start = west.val + 1) {forward backward : Prop}
    (right : ascent.RayProjection floor layout)
    (rightEnd : right.host (Fin.last floorLength) = 0)
    (toRight : InsideTunnel (wallInterval layout.wallRank (ascent.gap (right.host 0)))
      (wallInterval layout.wallRank east.castSucc) → forward)
    (back : left.reversed.RayProjection floor.reversed layout.reverse)
    (backEnd : back.host (Fin.last floorLength) = 0)
    (toLeft : InsideTunnel (wallInterval layout.reverse.wallRank (left.reversed.gap (back.host 0)))
      (wallInterval layout.reverse.wallRank west.rev.castSucc) → backward) : forward ∨ backward := by
  let front := back.unreverse
  have frontStart : front.host 0 = Fin.last leftLength := by
    change (back.host (0 : Fin (floorLength + 1)).rev).rev = _
    rw [Fin.rev_zero, backEnd, Fin.rev_zero]
  have distinct (i : Fin (leftLength + 1)) (j : Fin (ascentLength + 1)) : left.gap i ≠ ascent.gap j := by
    intro eq
    have value := congrArg Fin.val eq
    change left.start + i.val = ascent.start + j.val at value
    have := i.isLt
    omega
  have differentCuts (i : Fin leftLength) (j : Fin ascentLength) : left.junction i ≠ ascent.junction j := by
    intro eq
    exact distinct i.castSucc j.castSucc (by simp only [gap_castSucc, eq])
  have options := LaminarTunnels.containers_comparable
    (layout.laminar (distinct (front.host 0) (right.host 0)))
    (layout.ordered (floor.gap 0)).le (front.contains 0) (right.contains 0)
  rcases options with leftInside | rightInside
  · have atEnd := front.nesting_of_start right leftRays ascentRays differentCuts distinct leftInside
        (Fin.last floorLength)
    have westGap : ascent.gap 0 = west.succ := Fin.ext (by simpa [gap] using ascentStart)
    have backStart : front.host (Fin.last floorLength) = (back.host 0).rev := by
      change (back.host (Fin.last floorLength).rev).rev = _
      rw [Fin.rev_last]
    exact Or.inr (toLeft (by
      simpa only [ContainsGap, rightEnd, westGap, backStart, wallInterval, TunnelWallOrder.reverse,
        reversed_gap, Fin.rev_rev, Fin.rev_succ, Fin.rev_castSucc] using atEnd))
  · have eastGap : left.gap (Fin.last leftLength) = east.castSucc := Fin.ext leftEnd
    exact Or.inl (toRight (by simpa only [frontStart, eastGap] using rightInside))

/-- With rays on both inner arms, a valley between an opening west and
a final east has a nested entry in one reading direction. If both
projections cover the whole floor, the inner one gives the entry. -/
theorem nested_entry_of_alternating_four_turns
    (left : JunctionInterval n leftLength) (floor : JunctionInterval n floorLength)
    (ascent : JunctionInterval n ascentLength) (layout : TunnelWallOrder first word)
    (leftMarked : 0 < leftLength) (ascentMarked : 0 < ascentLength)
    (leftRays : ∀ j, (word (left.junction j)).switchWalls = true)
    (floorRays : ∀ j, (word (floor.junction j)).switchWalls = true)
    (ascentRays : ∀ j, (word (ascent.junction j)).switchWalls = true)
    {initialWest east west finalEast : Fin n}
    (initialKind : word initialWest = .west) (eastKind : word east = .east)
    (westKind : word west = .west) (finalKind : word finalEast = .east)
    (leftStart : left.start = initialWest.val+1) (leftEnd : left.start+leftLength = east.val)
    (floorStart : floor.start = east.val+1) (floorEnd : floor.start+floorLength = west.val)
    (ascentStart : ascent.start = west.val+1) (ascentEnd : ascent.start+ascentLength = finalEast.val) :
    NestedValleyEntry floor ascent layout finalEast ∨
      NestedValleyEntry floor.reversed left.reversed layout.reverse initialWest.rev := by
  rcases nested_entry_or_full_ascent_projection floor ascent layout ascentMarked floorRays ascentRays
    eastKind westKind finalKind floorStart floorEnd ascentStart ascentEnd with nested | ⟨right, rightEnd, toRight⟩
  · exact Or.inl nested
  let rw := fun j : Fin n => (word j.rev).reverseTurn
  have leftRaysRev (j : Fin leftLength) : (rw (left.reversed.junction j)).switchWalls = true := by
    simpa only [rw,reversed_junction,Fin.rev_rev,Junction.switchWalls_reverseTurn] using leftRays j.rev
  have floorRaysRev (j : Fin floorLength) : (rw (floor.reversed.junction j)).switchWalls = true := by
    simpa only [rw,reversed_junction,Fin.rev_rev,Junction.switchWalls_reverseTurn] using floorRays j.rev
  have revEast : rw west.rev = .east := by simp [rw,westKind,Junction.reverseTurn]
  have revWest : rw east.rev = .west := by simp [rw,eastKind,Junction.reverseTurn]
  have revFinal : rw initialWest.rev = .east := by simp [rw,initialKind,Junction.reverseTurn]
  have revFloorStart : floor.reversed.start = west.rev.val + 1 := by
    simp only [reversed,Fin.val_rev]
    have := west.isLt
    omega
  have revFloorEnd : floor.reversed.start + floorLength = east.rev.val := by
    simp only [reversed,Fin.val_rev]
    have := east.isLt
    omega
  have revLeftStart : left.reversed.start = east.rev.val + 1 := by
    simp only [reversed,Fin.val_rev]
    have := east.isLt
    omega
  have revLeftEnd : left.reversed.start + leftLength = initialWest.rev.val := by
    simp only [reversed,Fin.val_rev]
    have := initialWest.isLt
    omega
  rcases nested_entry_or_full_ascent_projection floor.reversed left.reversed layout.reverse leftMarked
    floorRaysRev leftRaysRev revEast revWest revFinal revFloorStart revFloorEnd revLeftStart revLeftEnd with
    nested | ⟨back, backEnd, toLeft⟩
  · exact Or.inr nested
  exact resolve_opposite_floor_projections left floor ascent layout leftRays ascentRays
    leftEnd floorStart floorEnd ascentStart right rightEnd toRight back backEnd toLeft

/-- When the lower projection revisits a host, its containing projection
revisits the same host as well. A return crosses the last departure edge
in reverse, and lifts uniquely across that edge. -/
theorem RayProjection.host_eq_of_nested_repeat
    {aLength bLength cLength : Nat}
    {inner : JunctionInterval n aLength} {middle : JunctionInterval n bLength}
    {outer : JunctionInterval n cLength} {layout : TunnelWallOrder first word}
    (low : inner.RayProjection middle layout) (high : outer.RayProjection middle layout)
    (outerRays : ∀ i, (word (outer.junction i)).switchWalls = true)
    (nested : ∀ p, outer.ContainsGap layout (high.host p) (inner.gap (low.host p)))
    {p q : Fin (bLength + 1)} (same : low.host p = low.host q) :
    high.host p = high.host q := by
  have near (j : Fin bLength) :
      (low.host j.castSucc).val ≤ (low.host j.succ).val + 1 ∧
        (low.host j.succ).val ≤ (low.host j.castSucc).val + 1 := by
    rcases low.follows j with same | ⟨i, _, slots⟩
    · rw [same]
      omega
    · rcases slots with ⟨source, target⟩ | ⟨source, target⟩ <;> rw [source, target] <;>
        simp only [Fin.val_castSucc, Fin.val_succ] <;> omega
  have samePage {a b : Fin (aLength+1)} {s t : Nat}
      (one : inner.AdjacentOnSide s a b) (two : inner.AdjacentOnSide t a b) : s = t := by
    obtain ⟨i, sideI, endsI⟩ := one
    obtain ⟨j, sideJ, endsJ⟩ := two
    have eq : i = j := by
      apply Fin.ext
      rcases endsI with ⟨srcI, dstI⟩ | ⟨srcI, dstI⟩ <;>
        rcases endsJ with ⟨srcJ, dstJ⟩ | ⟨srcJ, dstJ⟩
      all_goals
        have src := congrArg Fin.val (srcI.symm.trans srcJ)
        have dst := congrArg Fin.val (dstI.symm.trans dstJ)
        simp only [Fin.val_succ, Fin.val_castSucc] at src dst
        omega
    exact sideI.symm.trans (eq ▸ sideJ)
  have ordered (time : Nat) : ∀ (p q : Fin (bLength + 1)), q.val = time → p.val ≤ q.val →
      low.host p = low.host q → high.host p = high.host q := by
    induction time using Nat.strong_induction_on with
    | ind time ih =>
      intro p q qt pq same
      by_cases eq : p = q
      · exact congrArg high.host eq
      have early : p.val < q.val := lt_of_le_of_ne pq (fun vals => eq (Fin.ext vals))
      let final : Fin bLength := ⟨q.val - 1, by have := q.isLt; omega⟩
      have atEnd : final.succ = q := Fin.ext (by change q.val - 1 + 1 = q.val; omega)
      have previous : final.castSucc.val < time := by change q.val - 1 < time; omega
      rcases low.follows final with still | arrival
      · have holds := RayProjection.outer_stays_of_inner_stays low high outerRays (nested _) (nested _) still
        rw [atEnd] at still holds
        exact (ih final.castSucc.val previous p final.castSucc rfl
          (by change p.val ≤ q.val - 1; omega) (same.trans still)).trans holds.symm
      let visits := Finset.univ.filter (fun i : Fin (bLength + 1) => i.val < time ∧ low.host i = low.host q)
      have visited : p ∈ visits := Finset.mem_filter.mpr ⟨Finset.mem_univ p, by omega, same⟩
      let last := visits.max' ⟨p, visited⟩
      obtain ⟨lastBefore, lastHost⟩ := (Finset.mem_filter.mp (visits.max'_mem ⟨p, visited⟩)).2
      change last.val < time at lastBefore
      change low.host last = low.host q at lastHost
      have latest (i : Fin (bLength + 1)) (after : last.val < i.val) (before : i.val < time) :
          low.host i ≠ low.host q := by
        intro again
        have mem : i ∈ visits := Finset.mem_filter.mpr ⟨Finset.mem_univ i, before, again⟩
        have le : i ≤ last := visits.le_max' i mem
        exact (Nat.not_le_of_lt after) le
      let leave : Fin bLength := ⟨last.val, by have := q.isLt; omega⟩
      have atLast : leave.castSucc = last := rfl
      have notSame : low.host final.castSucc ≠ low.host q := by
        rw [← atEnd]
        intro same
        rcases arrival with ⟨k, _, ⟨src, dst⟩ | ⟨src, dst⟩⟩ <;> rw [src, dst] at same
        all_goals
          have impossible := congrArg Fin.val same
          simp only [Fin.val_succ, Fin.val_castSucc] at impossible
          omega
      have leavesEarly : leave.succ.val ≤ final.castSucc.val := by
        have different : last ≠ final.castSucc := fun eq => notSame (eq ▸ lastHost)
        have ne : last.val ≠ final.castSucc.val := fun eq => different (Fin.ext eq)
        change last.val + 1 ≤ q.val - 1
        change last.val ≠ q.val - 1 at ne
        omega
      have leaveHost : low.host leave.castSucc = low.host q := lastHost
      have leftMove : inner.AdjacentOnSide ((middle.junction leave).val % 2)
          (low.host leave.castSucc) (low.host leave.succ) := by
        apply (low.follows leave).resolve_left
        exact fun eq => latest leave.succ (Nat.lt_succ_self _) (leavesEarly.trans_lt previous) (eq.trans leaveHost)
      have avoid (i : Fin (bLength + 1)) (above : leave.succ.val ≤ i.val)
          (below : i.val ≤ final.castSucc.val) : (low.host i).val ≠ (low.host q).val := by
        exact fun eq => latest i (lt_of_lt_of_le (Nat.lt_succ_self _) above)
          (below.trans_lt previous) (Fin.ext eq)
      have along (delta : Nat) (bound : leave.succ.val + delta ≤ final.castSucc.val) :
          let i : Fin (bLength + 1) := ⟨leave.succ.val + delta, by have := final.castSucc.isLt; omega⟩
          (low.host i).val < (low.host q).val ↔ (low.host leave.succ).val < (low.host q).val := by
        induction delta with
        | zero => exact Iff.rfl
        | succ k ih =>
          let j : Fin bLength := ⟨leave.succ.val + k, by have := final.isLt; change _ ≤ final.val at bound; omega⟩
          have before : j.castSucc.val ≤ final.castSucc.val := by
            change leave.succ.val + k ≤ final.castSucc.val
            omega
          have cmp := ih before
          have adjacent := near j
          have nextNe := avoid j.succ (by change _ ≤ leave.succ.val + k + 1; omega) bound
          have prevNe := avoid j.castSucc (by change _ ≤ leave.succ.val + k; omega) before
          change (low.host j.succ).val < (low.host q).val ↔ _
          have preserve : (low.host j.succ).val < (low.host q).val ↔ (low.host j.castSucc).val < (low.host q).val := by
            omega
          exact preserve.trans cmp
      let delta := final.castSucc.val - leave.succ.val
      have atFinal : leave.succ.val + delta = final.castSucc.val := by omega
      have sign := along delta atFinal.le
      dsimp only at sign
      rw [show (⟨leave.succ.val + delta, _⟩ : Fin (bLength + 1)) = final.castSucc from Fin.ext atFinal] at sign
      have sameNeighbor : low.host leave.succ = low.host final.castSucc := by
        have moveLeft := near leave
        have moveRight := near final
        rw [leaveHost] at moveLeft
        rw [atEnd] at moveRight
        have leaveNe := avoid leave.succ le_rfl leavesEarly
        have finalNe := avoid final.castSucc leavesEarly le_rfl
        apply Fin.ext
        omega
      have side : (middle.junction leave).val % 2 = (middle.junction final).val % 2 := by
        rw [leaveHost, sameNeighbor] at leftMove
        rw [atEnd] at arrival
        exact samePage leftMove arrival.symm
      have prior : high.host leave.succ = high.host final.castSucc :=
        ih final.castSucc.val previous leave.succ final.castSucc rfl leavesEarly sameNeighbor
      have first : high.host leave.castSucc = high.host q := by
        have retreat : high.host leave.castSucc = high.host leave.succ ∨
            outer.AdjacentOnSide ((middle.junction leave).val % 2) (high.host leave.succ)
              (high.host leave.castSucc) :=
          (high.follows leave).imp Eq.symm (AdjacentOnSide.symm outer)
        have arrive := high.follows final
        rw [prior, side] at retreat
        rw [atEnd] at arrive
        have contained := nested leave.castSucc
        rw [leaveHost] at contained
        exact outer.follows_ray_unique layout outerRays retreat arrive contained (nested q)
      have fromP : high.host p = high.host last := ih last.val lastBefore p last rfl
        (visits.le_max' p visited) (same.trans lastHost.symm)
      exact fromP.trans first
  rcases le_total p.val q.val with le | le
  · exact ordered q.val p q rfl le same
  · exact (ordered p.val q p rfl le same.symm).symm

/-- A nested projection between the two ends of the inner host run
determines a projection of that run into the outer host run. -/
theorem RayProjection.factor_of_nested_backward
    {aLength bLength cLength : Nat}
    {inner : JunctionInterval n aLength} {middle : JunctionInterval n bLength}
    {outer : JunctionInterval n cLength} {layout : TunnelWallOrder first word}
    (low : inner.RayProjection middle layout) (high : outer.RayProjection middle layout)
    (outerRays : ∀ i, (word (outer.junction i)).switchWalls = true)
    (nested : ∀ p, outer.ContainsGap layout (high.host p) (inner.gap (low.host p)))
    (starts : low.host 0 = Fin.last aLength) (ends : low.host (Fin.last bLength) = 0) :
    ∃ factor : outer.RayProjection inner layout, ∀ p, factor.host (low.host p) = high.host p := by
  have reaches (i : Fin (aLength + 1)) : ∃ p, low.host p = i := by
    by_cases last : i = Fin.last aLength
    · exact ⟨0, starts.trans last.symm⟩
    have before : i.val < aLength := lt_of_le_of_ne (Fin.le_last _) (fun eq => last (Fin.ext eq))
    let j : Fin aLength := ⟨i.val, before⟩
    exact ⟨(low.firstCrossing starts ends j).cut.succ, (low.firstCrossing starts ends j).target⟩
  let pick (i : Fin (aLength + 1)) := (reaches i).choose
  have picks (i : Fin (aLength + 1)) : low.host (pick i) = i := (reaches i).choose_spec
  have agrees (i : Fin (aLength + 1)) (p : Fin (bLength + 1)) (eq : low.host p = i) :
      high.host (pick i) = high.host p :=
    low.host_eq_of_nested_repeat high outerRays nested ((picks i).trans eq.symm)
  let factor : outer.RayProjection inner layout := ⟨fun i => high.host (pick i), by
    intro i
    have held := nested (pick i)
    rwa [picks] at held, by
    intro j
    let hit := low.firstCrossing starts ends j
    have a := agrees j.succ hit.cut.castSucc hit.source
    have b := agrees j.castSucc hit.cut.succ hit.target
    have step := high.follows hit.cut
    change high.host (pick j.succ) = high.host (pick j.castSucc) ∨ _
    rw [a, b, hit.side]
    exact step.imp Eq.symm (AdjacentOnSide.symm outer)⟩
  exact ⟨factor, fun p => agrees (low.host p) p rfl⟩

/-- Projecting a host run into a higher run also projects any middle
run it already hosts. -/
def RayProjection.comp
    {highLength middleLength lowLength : Nat}
    {high : JunctionInterval n highLength} {middle : JunctionInterval n middleLength}
    {low : JunctionInterval n lowLength} {layout : TunnelWallOrder first word}
    (up : high.RayProjection middle layout) (down : middle.RayProjection low layout) :
    high.RayProjection low layout where
  host p := up.host (down.host p)
  contains p := by
    have inner := down.contains p
    have outer := up.contains (down.host p)
    exact ⟨outer.1.trans inner.1,inner.2.trans outer.2⟩
  follows j := by
    rcases down.follows j with stayed | ⟨k,side,⟨source,target⟩ | ⟨source,target⟩⟩
    · exact Or.inl (congrArg up.host stayed)
    · rw [source,target,← side]
      exact up.follows k
    · rw [source,target,← side]
      exact (up.follows k).imp Eq.symm (AdjacentOnSide.symm high)

/-- A ray projected onto a non-neighbor side of an endpoint of the host
cannot change hosts while it stays in that projection. -/
theorem RayProjection.host_stays_at_end_on_turn_side
    {hostLength lowLength : Nat} {host : JunctionInterval n hostLength}
    {low : JunctionInterval n lowLength} {layout : TunnelWallOrder first word}
    (route : host.RayProjection low layout) (j : Fin lowLength)
    (start : route.host j.castSucc = Fin.last hostLength)
    (side : (low.junction j).val%2 = (host.start+hostLength)%2) :
    route.host j.succ = Fin.last hostLength := by
  rcases route.follows j with stayed | ⟨k,kSide,⟨atK,_⟩ | ⟨atK,_⟩⟩
  · exact stayed.trans start
  · have v : hostLength = k.val := congrArg Fin.val (start.symm.trans atK)
    exact (k.isLt.ne v.symm).elim
  · have v : hostLength = k.val+1 := congrArg Fin.val (start.symm.trans atK)
    have parity : (host.start+k.val)%2 = (host.start+hostLength)%2 := kSide.trans side
    omega


/-- Advance a projection of the floor into a descent, short of its far
end. At the attaching turn, the ascent projection keeps the next
floor gap inside the turn's outer tunnel. -/
private theorem nested_forward_projection_step
    {n aLength bLength cLength k : Nat} {ascent : JunctionInterval n cLength}
    {outer : JunctionInterval n aLength} {middle : JunctionInterval n bLength}
    {first : Bool} {word : Fin n → Junction} {layout : TunnelWallOrder first word}
    (aRays : ∀ j : Fin aLength, (word (outer.junction j)).switchWalls = true)
    (bRays : ∀ j : Fin bLength, (word (middle.junction j)).switchWalls = true)
    (cRays : ∀ j : Fin cLength, (word (ascent.junction j)).switchWalls = true)
    {east : Fin n} (eastKind : word east = .east)
    (cEnd : ascent.start+cLength = east.val) (aStart : outer.start = east.val+1)
    (_bBefore : middle.start+bLength ≤ east.val)
    (outerHosts : ascent.RayProjection outer layout) (outerAtStart : outerHosts.host 0 = Fin.last cLength)
    (middleHosts : ascent.RayProjection middle layout) (middleAtStart : middleHosts.host 0 = Fin.last cLength)
    (within : k < bLength) (route : outer.RayProjection (middle.takePrefix k within.le) layout)
    (start : route.host 0 = 0) (far : route.host (Fin.last k) ≠ Fin.last aLength) :
    let j : Fin bLength := ⟨k,within⟩
    let cut := middle.junction j
    let host := route.host (Fin.last k)
    ∃ q, (q = host ∨ outer.AdjacentOnSide (cut.val%2) host q) ∧ outer.ContainsGap layout q cut.succ := by
  dsimp only
  let t := wallInterval layout.wallRank
  have eastTurn : (word east).switchWalls = false := by rw [eastKind]; rfl
  have aFirst : outer.gap 0 = east.succ := Fin.ext (by simpa [gap] using aStart)
  have cLast : ascent.gap (Fin.last cLength) = east.castSucc := Fin.ext cEnd
  have disjointCuts (a : Fin aLength) (b : Fin bLength) : outer.junction a ≠ middle.junction b := by
    intro eq
    have val := congrArg Fin.val eq
    change outer.start+a.val = middle.start+b.val at val
    have := b.isLt
    omega
  have agree {k : Nat} (within : k ≤ bLength)
      (route : outer.RayProjection (middle.takePrefix k within) layout) (start : route.host 0 = 0)
      (p : Fin (k+1)) :
      outerHosts.host (route.host p) = middleHosts.host (p.castLE (Nat.succ_le_succ within)) := by
    have same : (outerHosts.comp route).host 0 = (middleHosts.takePrefix k within).host 0 := by
      change outerHosts.host (route.host 0) = middleHosts.host 0
      rw [start,outerAtStart,middleAtStart]
    exact (outerHosts.comp route).host_eq_of_start (middleHosts.takePrefix k within) cRays same p
  let j : Fin bLength := ⟨k,within⟩
  let cut := middle.junction j
  let host := route.host (Fin.last k)
  have held : outer.ContainsGap layout host cut.castSucc := route.contains (Fin.last k)
  by_cases init : host = 0
  · by_cases sameSide : east.val % 2 = cut.val % 2
    · have different : east ≠ cut := by
        intro eq
        have val := congrArg Fin.val eq
        change east.val = middle.start+j.val at val
        have := j.isLt
        omega
      have lowerHost := agree within.le route start (Fin.last k)
      change outerHosts.host host = middleHosts.host j.castSucc at lowerHost
      rw [init,outerAtStart] at lowerHost
      have stable := middleHosts.host_stays_at_end_on_turn_side j lowerHost.symm (sameSide.symm.trans
        (congrArg (fun v : Nat => v%2) cEnd.symm))
      have bands := TunnelForest.turn_ray_regions layout different sameSide eastTurn (bRays j)
      simp only [turnInner,turnOuter,eastKind,ite_true] at bands
      have inLeft : InsideTunnel (t cut.castSucc) (t east.succ) := by
        change InsideTunnel (t cut.castSucc) (t (outer.gap host)) at held
        rwa [init,aFirst] at held
      have inRight : InsideTunnel (t cut.succ) (t east.castSucc) := by
        simpa only [ContainsGap,stable,cLast,gap_succ] using middleHosts.contains j.succ
      have nextInside : InsideTunnel (t cut.succ) (t east.succ) := by
        rcases bands with direct | between
        · exact direct.2.resolve_left (fun h => h inRight)
        · have good := layout.ordered cut.castSucc
          change (t cut.castSucc).1 < (t cut.castSucc).2 at good
          rcases between.2.2 with low | high
          · exact False.elim ((inLeft.1.trans good).not_gt low.1)
          · exact False.elim ((good.trans inLeft.2).not_gt high.1)
      refine ⟨0,Or.inl init.symm,?_⟩
      change InsideTunnel (t cut.succ) (t (outer.gap 0))
      rwa [aFirst]
    · have positive : 0 < aLength := by
        have notLast : (0 : Fin (aLength+1)) ≠ Fin.last aLength := init ▸ far
        by_contra! no
        exact notLast (Fin.ext (by simp; omega))
      let f : Fin aLength := ⟨0,positive⟩
      have page : (outer.junction f).val % 2 = cut.val % 2 := by
        change (outer.start+0)%2 = _
        omega
      have neighbor : outer.AdjacentOnSide (cut.val%2) host f.succ :=
        ⟨f,page,Or.inl ⟨init,rfl⟩⟩
      rcases outer.follows_ray_on_side layout aRays cut (fun j => disjointCuts j _) host f.succ neighbor false held
        with stays | moves
      · exact ⟨host,Or.inl rfl,stays⟩
      · exact ⟨f.succ,Or.inr neighbor,moves⟩
  · have behind : 0 < host.val := Nat.pos_of_ne_zero fun z => init (Fin.ext z)
    have before : host.val < aLength := Fin.lt_last_iff_ne_last.mpr far
    exact outer.follows_ray_of_interior layout aRays cut (fun q => disjointCuts q _) behind before false held

/-- A floor path with an ascent projection also reaches the end of a
final-descent projection started below the ascent's last tunnel. -/
theorem reaches_end_of_nested_descent
    {n aLength bLength cLength : Nat} (ascent : JunctionInterval n cLength)
    (outer : JunctionInterval n aLength) (middle : JunctionInterval n bLength)
    {first : Bool} {word : Fin n → Junction} (layout : TunnelWallOrder first word)
    (marked : 0 < cLength)
    (bRays : ∀ j : Fin bLength, (word (middle.junction j)).switchWalls = true)
    (aRays : ∀ j : Fin aLength, (word (outer.junction j)).switchWalls = true)
    (cRays : ∀ j : Fin cLength, (word (ascent.junction j)).switchWalls = true)
    {west east : Fin n} (westKind : word west = .west) (eastKind : word east = .east)
    (bEnd : middle.start+bLength = west.val) (cStart : ascent.start = west.val+1)
    (cEnd : ascent.start+cLength = east.val) (aStart : outer.start = east.val+1)
    (_bBefore : middle.start+bLength ≤ east.val)
    (outerHosts : ascent.RayProjection outer layout) (outerAtStart : outerHosts.host 0 = Fin.last cLength)
    (middleHosts : ascent.RayProjection middle layout) (middleAtStart : middleHosts.host 0 = Fin.last cLength)
    (middleAtEnd : middleHosts.host (Fin.last bLength) = 0)
    (begins : outer.ContainsGap layout 0 (middle.gap 0)) :
    ∃ k, ∃ within : k ≤ bLength, ∃ route : outer.RayProjection (middle.takePrefix k within) layout,
      route.host 0 = 0 ∧ route.host (Fin.last k) = Fin.last aLength := by
  let t := wallInterval layout.wallRank
  have cFirst : ascent.gap 0 = west.succ := Fin.ext (by change ascent.start+0 = west.val+1; simpa using cStart)
  have agree {k : Nat} (within : k ≤ bLength)
      (route : outer.RayProjection (middle.takePrefix k within) layout) (start : route.host 0 = 0)
      (p : Fin (k+1)) :
      outerHosts.host (route.host p) = middleHosts.host (p.castLE (Nat.succ_le_succ within)) := by
    have same : (outerHosts.comp route).host 0 = (middleHosts.takePrefix k within).host 0 := by
      change outerHosts.host (route.host 0) = middleHosts.host 0
      rw [start,outerAtStart,middleAtStart]
    exact (outerHosts.comp route).host_eq_of_start (middleHosts.takePrefix k within) cRays same p
  have routes (k : Nat) (within : k ≤ bLength) :
      ∃ l, ∃ le : l ≤ k, ∃ route : outer.RayProjection (middle.takePrefix l (le.trans within)) layout,
        route.host 0 = 0 ∧ (route.host (Fin.last l) = Fin.last aLength ∨ l = k) := by
    induction k with
    | zero =>
      refine ⟨0,le_rfl,⟨fun _ => 0,?_ ,fun _ => Or.inl rfl⟩,rfl,Or.inr rfl⟩
      intro p
      have eq : p = 0 := Fin.ext (by have := p.isLt; omega)
      subst p
      exact begins
    | succ k ih =>
      obtain ⟨l,le,route,start,atEnd⟩ := ih (Nat.le_of_succ_le within)
      rcases atEnd with far | eq
      · exact ⟨l,le.trans (Nat.le_succ _),route,start,Or.inl far⟩
      subst l
      by_cases far : route.host (Fin.last k) = Fin.last aLength
      · exact ⟨k,Nat.le_succ _,route,start,Or.inl far⟩
      have next := nested_forward_projection_step aRays bRays cRays eastKind cEnd aStart _bBefore
        outerHosts outerAtStart middleHosts middleAtStart (show k < bLength from within) route start far
      obtain ⟨q,step,inQ⟩ := next
      obtain ⟨extended,firstHost,_⟩ := append_host within route q step inQ
      exact ⟨k+1,le_rfl,extended,firstHost.trans start,Or.inr rfl⟩
  obtain ⟨k,hk,route,start,finish⟩ := routes bLength le_rfl
  rcases finish with far | entire
  · exact ⟨k,hk,route,start,far⟩
  subst k
  change outer.RayProjection middle layout at route
  let host := route.host (Fin.last bLength)
  by_cases far : host = Fin.last aLength
  · exact ⟨bLength,le_rfl,route,start,far⟩
  have agreement := agree le_rfl route start (Fin.last bLength)
  change outerHosts.host host = middleHosts.host (Fin.last bLength) at agreement
  rw [middleAtEnd] at agreement
  have nonzero : host ≠ 0 := by
    intro zero
    have impossible := agreement
    rw [zero,outerAtStart] at impossible
    exact (Nat.ne_of_gt marked) (congrArg Fin.val impossible)
  obtain ⟨q,⟨i,side,near | near⟩⟩ := outer.exists_adjacent_on_side_of_interior (Nat.mod_lt _ (by decide))
    (Nat.pos_of_ne_zero (fun zero => nonzero (Fin.ext zero))) (Fin.lt_last_iff_ne_last.mpr far)
  all_goals
    have distinct : outer.junction i ≠ west := by
      intro eq
      have counts := congrArg Fin.val eq
      change outer.start+i.val = west.val at counts
      omega
    have incident : outer.gap host = (outer.junction i).castSucc ∨ outer.gap host = (outer.junction i).succ := by
      first | exact Or.inl (near.1 ▸ outer.gap_castSucc i) | exact Or.inr (near.1 ▸ outer.gap_succ i)
    have westTurn : (word west).switchWalls = false := by rw [westKind]; rfl
    have force := layout.same_side_ray_turn_force_inside distinct side (aRays i) westTurn incident
    simp only [turnInner,turnOuter,westKind,show Junction.west ≠ .east by decide,ite_false] at force
    have held := route.contains (Fin.last bLength)
    change InsideTunnel (t (middle.gap (Fin.last bLength))) (t (outer.gap host)) at held
    rw [show middle.gap (Fin.last bLength) = west.castSucc from Fin.ext bEnd] at held
    have nested := outerHosts.contains host
    change InsideTunnel (t (outer.gap host)) (t (ascent.gap (outerHosts.host host))) at nested
    rw [agreement,cFirst] at nested
    exact (Nat.lt_asymm (force held).1 nested.1).elim


/-- On the west turn's page, the first ascent tunnel of a projection
has no incident ray, so the path stays at that host. -/
theorem RayProjection.host_stays_at_start_on_west_side
    {hostLength lowLength : Nat} {host : JunctionInterval n hostLength}
    {low : JunctionInterval n lowLength} {layout : TunnelWallOrder first word}
    (route : host.RayProjection low layout) (j : Fin lowLength)
    (start : route.host j.castSucc = 0)
    {west : Fin n} (westStart : host.start = west.val+1)
    (side : (low.junction j).val%2 = west.val%2) :
    route.host j.succ = 0 := by
  rcases route.follows j with stayed | ⟨k,kSide,⟨atK,_⟩ | ⟨atK,_⟩⟩
  · exact stayed.trans start
  · have v : 0 = k.val := congrArg Fin.val (start.symm.trans atK)
    have parity : (host.start+k.val)%2 = west.val%2 := kSide.trans side
    omega
  · have v : 0 = k.val+1 := congrArg Fin.val (start.symm.trans atK)
    omega

/-- A projected descent cannot leave the ascent at its west-side end
when the floor projects all the way between the two turns and enters
inside the descent at the east turn. -/
theorem nested_descent_cannot_leave_ascent
    {n aLength bLength cLength s : Nat} (ascent : JunctionInterval n cLength)
    (outer : JunctionInterval n aLength) (middle : JunctionInterval n bLength)
    {first : Bool} {word : Fin n → Junction} (layout : TunnelWallOrder first word)
    (marked : 0 < cLength)
    (bRays : ∀ j : Fin bLength, (word (middle.junction j)).switchWalls = true)
    (aRays : ∀ j : Fin aLength, (word (outer.junction j)).switchWalls = true)
    (cRays : ∀ j : Fin cLength, (word (ascent.junction j)).switchWalls = true)
    {west east : Fin n} (westKind : word west = .west) (eastKind : word east = .east)
    (bEnd : middle.start+bLength = west.val) (cStart : ascent.start = west.val+1)
    (cEnd : ascent.start+cLength = east.val) (aStart : outer.start = east.val+1)
    (_bBefore : middle.start+bLength ≤ east.val)
    (within : s < aLength) (outerHosts : ascent.RayProjection (outer.takePrefix s within.le) layout)
    (outerAtStart : outerHosts.host 0 = Fin.last cLength)
    (outerAtEnd : outerHosts.host (Fin.last s) = 0)
    (middleHosts : ascent.RayProjection middle layout) (middleAtStart : middleHosts.host 0 = Fin.last cLength)
    (middleAtEnd : middleHosts.host (Fin.last bLength) = 0)
    (begins : outer.ContainsGap layout 0 (middle.gap 0))
    (exitSide : (outer.junction ⟨s,within⟩).val%2 = west.val%2)
    (exits : ¬ ascent.ContainsGap layout 0 (outer.junction ⟨s,within⟩).succ) : False := by
  let t := wallInterval layout.wallRank
  let track := outer.takePrefix s within.le
  let edge : Fin aLength := ⟨s,within⟩
  have edgeGap : track.gap (Fin.last s) = (outer.junction edge).castSucc := rfl
  have cFirst : ascent.gap 0 = west.succ := Fin.ext (by change ascent.start+0 = west.val+1; simpa using cStart)
  have westTurn : (word west).switchWalls = false := by rw [westKind]; rfl
  have trackRays (j : Fin s) : (word (track.junction j)).switchWalls = true := aRays (j.castLE within.le)
  have positive : 0 < s := by
    by_contra! empty
    have eq : (Fin.last s : Fin (s+1)) = 0 := Fin.ext (Nat.eq_zero_of_le_zero empty)
    rw [eq,outerAtStart] at outerAtEnd
    exact (Nat.ne_of_gt marked) (congrArg Fin.val outerAtEnd)
  have agree {k : Nat} (bound : k ≤ bLength)
      (route : track.RayProjection (middle.takePrefix k bound) layout) (start : route.host 0 = 0)
      (p : Fin (k+1)) :
      outerHosts.host (route.host p) = middleHosts.host (p.castLE (Nat.succ_le_succ bound)) := by
    have same : (outerHosts.comp route).host 0 = (middleHosts.takePrefix k bound).host 0 := by
      change outerHosts.host (route.host 0) = middleHosts.host 0
      rw [start,outerAtStart,middleAtStart]
    exact (outerHosts.comp route).host_eq_of_start (middleHosts.takePrefix k bound) cRays same p
  have all (k : Nat) (bound : k ≤ bLength) :
      ∃ route : track.RayProjection (middle.takePrefix k bound) layout, route.host 0 = 0 := by
    induction k with
    | zero =>
      refine ⟨⟨fun _ => 0,?_ ,fun _ => Or.inl rfl⟩,rfl⟩
      intro p
      have eq : p = 0 := Fin.ext (by have := p.isLt; omega)
      subst p
      exact begins
    | succ k ih =>
      have strict : k < bLength := bound
      obtain ⟨route,start⟩ := ih strict.le
      let j : Fin bLength := ⟨k,strict⟩
      let cut := middle.junction j
      let host := route.host (Fin.last k)
      have held : track.ContainsGap layout host cut.castSucc := route.contains (Fin.last k)
      have different (i : Fin aLength) : outer.junction i ≠ cut := by
        intro eq
        have v := congrArg Fin.val eq
        change outer.start+i.val = middle.start+k at v
        omega
      have step : ∃ q, (q = host ∨ track.AdjacentOnSide (cut.val%2) host q) ∧
          track.ContainsGap layout q cut.succ := by
        by_cases last : host = Fin.last s
        · by_cases side : cut.val%2 = west.val%2
          · have sameSide := exitSide.trans side.symm
            have current : InsideTunnel (t cut.castSucc) (t (outer.junction edge).castSucc) := by
              simpa only [ContainsGap,last,edgeGap] using held
            have across := ray_interiors_iff_of_noncrossing (different edge) sameSide (aRays edge)
              layout.ordered layout.laminar (layout.step (outer.junction edge))
              (layout.links _ _ (different edge) sameSide)
            have carries := across.mp (Or.inl current)
            rcases carries with still | moved
            · exact ⟨host,Or.inl rfl,by simpa only [ContainsGap,last,edgeGap] using still⟩
            · have alignment := agree strict.le route start (Fin.last k)
              change outerHosts.host host = middleHosts.host j.castSucc at alignment
              rw [last,outerAtEnd] at alignment
              have keeps := middleHosts.host_stays_at_start_on_west_side j alignment.symm cStart side
              have inAscent : InsideTunnel (t cut.succ) (t (ascent.gap 0)) := by
                simpa only [ContainsGap,keeps,gap_succ] using middleHosts.contains j.succ
              have diff : ascent.gap 0 ≠ (outer.junction edge).succ := by
                intro eq
                have v := congrArg Fin.val eq
                change ascent.start = outer.start+s+1 at v
                omega
              have relative := LaminarTunnels.containers_comparable (layout.laminar diff)
                (layout.ordered cut.succ).le inAscent moved
              rcases relative with cInside | dInside
              · have dInsideC : InsideTunnel (t (outer.junction edge).castSucc) (t (ascent.gap 0)) := by
                  have heldAtEnd := outerHosts.contains (Fin.last s)
                  change InsideTunnel (t (track.gap (Fin.last s)))
                    (t (ascent.gap (outerHosts.host (Fin.last s)))) at heldAtEnd
                  rwa [outerAtEnd,edgeGap] at heldAtEnd
                have pair : BelowTunnel (t (outer.junction edge).castSucc) (t (outer.junction edge).succ) ∨
                    BelowTunnel (t (outer.junction edge).succ) (t (outer.junction edge).castSucc) := by
                  have step := layout.step (outer.junction edge)
                  have ray := aRays edge
                  generalize word (outer.junction edge) = kind at step ray
                  generalize tunnelPhase first word (outer.junction edge).castSucc = phase at step
                  cases kind <;> cases phase <;> simp_all [t,Junction.switchWalls,TunnelStep]
                have wd := layout.ordered (outer.junction edge).castSucc
                change (t (outer.junction edge).castSucc).1 < (t (outer.junction edge).castSucc).2 at wd
                simp only [t,InsideTunnel,BelowTunnel] at cInside dInsideC pair wd
                omega
              · exact (exits dInside).elim
          · let previous : Fin s := ⟨s-1,by omega⟩
            have page : (track.junction previous).val % 2 = cut.val % 2 := by
              change (outer.start+(s-1))%2 = _
              change (outer.start+s)%2 = west.val%2 at exitSide
              omega
            have near : track.AdjacentOnSide (cut.val%2) host previous.castSucc :=
              ⟨previous,page,Or.inr ⟨last.trans (Fin.ext (by change s=s-1+1; omega)),rfl⟩⟩
            have apart (i : Fin s) : track.junction i ≠ cut := different (i.castLE within.le)
            rcases track.follows_ray_on_side layout trackRays cut apart host previous.castSucc near false held
              with stays | crosses
            · exact ⟨host,Or.inl rfl,stays⟩
            · exact ⟨previous.castSucc,Or.inr near,crosses⟩
        · exact nested_forward_projection_step trackRays bRays cRays eastKind cEnd aStart _bBefore
            outerHosts outerAtStart middleHosts middleAtStart strict route start last
      obtain ⟨q,move,inside⟩ := step
      obtain ⟨extended,begin,_⟩ := append_host strict route q move inside
      exact ⟨extended,begin.trans start⟩
  obtain ⟨route,start⟩ := all bLength le_rfl
  change track.RayProjection middle layout at route
  let host := route.host (Fin.last bLength)
  let index : Fin (aLength+1) := host.castLE (Nat.succ_le_succ within.le)
  have aligned := agree le_rfl route start (Fin.last bLength)
  change outerHosts.host host = middleHosts.host (Fin.last bLength) at aligned
  rw [middleAtEnd] at aligned
  have nonzero : 0 < index.val := by
    by_contra! no
    have zero : host = 0 := Fin.ext (Nat.eq_zero_of_le_zero no)
    rw [zero,outerAtStart] at aligned
    exact (Nat.ne_of_gt marked) (congrArg Fin.val aligned)
  have notLast : index.val < aLength := host.isLt.trans_le within
  obtain ⟨q,⟨i,side,near | near⟩⟩ := outer.exists_adjacent_on_side_of_interior
    (Nat.mod_lt _ (by decide)) nonzero notLast
  all_goals
    have distinct : outer.junction i ≠ west := by
      intro eq
      have v := congrArg Fin.val eq
      change outer.start+i.val = west.val at v
      omega
    have incident : outer.gap index = (outer.junction i).castSucc ∨ outer.gap index = (outer.junction i).succ := by
      first | exact Or.inl (near.1 ▸ outer.gap_castSucc i) | exact Or.inr (near.1 ▸ outer.gap_succ i)
    have force := layout.same_side_ray_turn_force_inside distinct side (aRays i) westTurn incident
    simp only [turnInner,turnOuter,westKind,show Junction.west ≠ .east by decide,ite_false] at force
    have held := route.contains (Fin.last bLength)
    change InsideTunnel (t (middle.gap (Fin.last bLength))) (t (outer.gap index)) at held
    rw [show middle.gap (Fin.last bLength) = west.castSucc from Fin.ext bEnd] at held
    have nested := outerHosts.contains host
    change InsideTunnel (t (outer.gap index)) (t (ascent.gap (outerHosts.host host))) at nested
    rw [aligned,cFirst] at nested
    exact (Nat.lt_asymm (force held).1 nested.1).elim

/-- In a nested projection, every gap of the final descent has a host
on the ascent. -/
theorem nested_descent_projects_into_ascent
    {n aLength bLength cLength : Nat} (ascent : JunctionInterval n cLength)
    (outer : JunctionInterval n aLength) (middle : JunctionInterval n bLength)
    {first : Bool} {word : Fin n → Junction} (layout : TunnelWallOrder first word)
    (marked : 0 < cLength)
    (bRays : ∀ j : Fin bLength, (word (middle.junction j)).switchWalls = true)
    (aRays : ∀ j : Fin aLength, (word (outer.junction j)).switchWalls = true)
    (cRays : ∀ j : Fin cLength, (word (ascent.junction j)).switchWalls = true)
    {west east : Fin n} (westKind : word west = .west) (eastKind : word east = .east)
    (bEnd : middle.start+bLength = west.val) (cStart : ascent.start = west.val+1)
    (cEnd : ascent.start+cLength = east.val) (aStart : outer.start = east.val+1)
    (bBefore : middle.start+bLength ≤ east.val)
    (middleHosts : ascent.RayProjection middle layout) (middleAtStart : middleHosts.host 0 = Fin.last cLength)
    (middleAtEnd : middleHosts.host (Fin.last bLength) = 0)
    (begins : outer.ContainsGap layout 0 (middle.gap 0)) :
    ∃ route : ascent.RayProjection outer layout, route.host 0 = Fin.last cLength := by
  obtain ⟨k,bound,route,start,endAt⟩ := exists_maximal_projection_from_east ascent outer layout marked
    cRays aRays eastKind cEnd aStart
  rcases endAt with full | ⟨exit,idx,atEnd,side,exits⟩
  · subst k
    exact ⟨route,start⟩
  · have short : k < aLength := idx ▸ exit.isLt
    have sideW : (outer.junction exit).val%2 = west.val%2 := by
      change (outer.start+exit.val)%2 ≠ (ascent.start+0)%2 at side
      change (outer.start+exit.val)%2 = west.val%2
      omega
    have exitEq : exit = ⟨k,short⟩ := Fin.ext idx
    subst exit
    exact (nested_descent_cannot_leave_ascent ascent outer middle layout marked bRays aRays cRays
      westKind eastKind bEnd cStart cEnd aStart bBefore short route start atEnd middleHosts
      middleAtStart middleAtEnd begins sideW exits).elim

/-- The first descent follows a nested opening arm all the way through it.
The next junction approaches the far end from outside on the free page. -/
theorem maximal_opening_projection_inside_ascent
    {aLength bLength cLength : Nat}
    (a : JunctionInterval n aLength) (b : JunctionInterval n bLength)
    (c : JunctionInterval n cLength) (layout : TunnelWallOrder first word) (marked : 0 < aLength)
    (aRays : ∀ j, (word (a.junction j)).switchWalls = true)
    (bRays : ∀ j, (word (b.junction j)).switchWalls = true)
    (cRays : ∀ j, (word (c.junction j)).switchWalls = true)
    {e u : Fin n} (eKind : word e = .east) (uKind : word u = .west)
    (aEnd : a.start + aLength = e.val) (bStart : b.start = e.val + 1)
    (bEnd : b.start + bLength = u.val) (cStart : c.start = u.val + 1)
    (high : c.RayProjection b layout) (highEnd : high.host (Fin.last bLength) = 0)
    (inside : c.ContainsGap layout (high.host 0) e.castSucc) :
    ∃ k, ∃ within : k ≤ bLength, ∃ low : a.RayProjection (b.takePrefix k within) layout,
      low.host 0 = Fin.last aLength ∧ low.host (Fin.last k) = 0 ∧
      (∃ factor : c.RayProjection a layout,
        ∀ p : Fin (k + 1), factor.host (low.host p) = high.host (p.castLE (Nat.succ_le_succ within))) ∧
      ∃ exit : Fin n, exit.val = b.start + k ∧ exit.val % 2 ≠ a.start % 2 ∧
        ∀ s, (layout.wallRank (s, exit.succ)).val < (wallInterval layout.wallRank (a.gap 0)).1 ∨
          (wallInterval layout.wallRank (a.gap 0)).2 < (layout.wallRank (s, exit.succ)).val := by
  obtain ⟨k, within, low, starts, stops⟩ := exists_maximal_projection_from_east a b layout marked
    aRays bRays eKind aEnd bStart
  have g (p : Fin (aLength + 1)) (q : Fin (cLength + 1)) : a.gap p ≠ c.gap q := by
    intro eq
    have pos := congrArg Fin.val eq
    change a.start + p.val = c.start + q.val at pos
    have := p.isLt
    omega
  have j (p : Fin aLength) (q : Fin cLength) : a.junction p ≠ c.junction q := by
    intro eq
    exact g p.castSucc q.castSucc (by simp only [gap_castSucc, eq])
  have aLast : a.gap (Fin.last aLength) = e.castSucc := Fin.ext aEnd
  have anchored : c.ContainsGap layout ((high.takePrefix k within).host 0) (a.gap (low.host 0)) := by
    simpa only [RayProjection.takePrefix, Fin.castLE_zero, starts, aLast] using inside
  have nested := low.nesting_of_start (high.takePrefix k within) aRays cRays j g anchored
  have exitCertificate :
      low.host (Fin.last k) = 0 ∧
      ∃ exit : Fin n, exit.val = b.start + k ∧ exit.val % 2 ≠ a.start % 2 ∧
        ∀ s, (layout.wallRank (s, exit.succ)).val < (wallInterval layout.wallRank (a.gap 0)).1 ∨
          (wallInterval layout.wallRank (a.gap 0)).2 < (layout.wallRank (s, exit.succ)).val := by
    rcases stops with full | ⟨edge, atCut, atEnd, side, outside⟩
    · subst k
      change a.RayProjection b layout at low
      have cFirst : c.gap 0 = u.succ := Fin.ext (by simpa only [gap, Fin.val_zero, Nat.add_zero, Fin.val_succ] using cStart)
      have lastHost : (high.takePrefix bLength within).host (Fin.last bLength) = 0 := by
        change high.host ((Fin.last bLength).castLE (Nat.succ_le_succ within)) = 0
        rwa [show (Fin.last bLength).castLE (Nat.succ_le_succ within) = Fin.last bLength from Fin.ext rfl]
      have nestedLast := nested (Fin.last bLength)
      rw [lastHost, ContainsGap, cFirst] at nestedLast
      have finishes : low.host (Fin.last bLength) = 0 := by
        by_contra short
        exact low.cannot_finish_inside_west_outer aRays bRays aEnd bStart bEnd eKind uKind
          starts short nestedLast
      rw [finishes] at nestedLast
      refine ⟨finishes, u, bEnd.symm, ?_, fun s => ?_⟩
      · intro same
        let firstRay : Fin aLength := ⟨0, marked⟩
        have ne : a.junction firstRay ≠ u := by
          intro eq
          have pos := congrArg Fin.val eq
          change a.start + 0 = u.val at pos
          omega
        have parity : (a.junction firstRay).val % 2 = u.val % 2 := by
          change (a.start + 0) % 2 = _
          simpa only [Nat.add_zero] using same.symm
        have uTurn : (word u).switchWalls = false := by rw [uKind]; rfl
        have notEast : Junction.west ≠ .east := by decide
        have last := low.contains (Fin.last bLength)
        have lastGap : b.gap (Fin.last bLength) = u.castSucc := Fin.ext bEnd
        rw [finishes, ContainsGap, lastGap] at last
        have force := layout.same_side_ray_turn_force_inside ne parity (aRays firstRay) uTurn
          (g := a.gap 0) (Or.inl rfl)
        simp only [turnInner, turnOuter, uKind, notEast, ↓reduceIte] at force
        exact (Nat.lt_asymm (force last).1 nestedLast.1)
      · cases s
        · exact Or.inl nestedLast.1
        · exact Or.inr nestedLast.2
    · let cut := b.junction edge
      have prev : (b.takePrefix k within).gap (Fin.last k) = cut.castSucc := Fin.ext (by
        change b.start + k = b.start + edge.val
        rw [atCut])
      have enters : a.ContainsGap layout 0 cut.castSucc := by
        have held := low.contains (Fin.last k)
        rwa [atEnd, prev] at held
      have ray : (word cut).switchWalls = true := bRays edge
      have revRay : ((word cut.rev.rev).reverseTurn).switchWalls = true := by
        simpa only [Fin.rev_rev, Junction.switchWalls_reverseTurn] using ray
      have revIn : InsideTunnel (wallInterval layout.reverse.wallRank cut.rev.succ)
          (wallInterval layout.reverse.wallRank (a.gap 0).rev) := by
        simpa only [ContainsGap, wallInterval, TunnelWallOrder.reverse, Fin.rev_succ, Fin.rev_rev] using enters
      have revOut : ¬ InsideTunnel (wallInterval layout.reverse.wallRank cut.rev.castSucc)
          (wallInterval layout.reverse.wallRank (a.gap 0).rev) := by
        simpa only [ContainsGap, wallInterval, TunnelWallOrder.reverse, Fin.rev_castSucc, Fin.rev_rev] using outside
      refine ⟨atEnd, cut, by change b.start + edge.val = b.start + k; rw [atCut], ?_, fun s => ?_⟩
      · simpa only [cut, junction, Fin.val_zero, Nat.add_zero] using side
      · simpa only [wallInterval, TunnelWallOrder.reverse, Fin.rev_castSucc, Fin.rev_rev] using
          external_wall_of_ray_entry layout.reverse cut.rev revRay revIn revOut s
  obtain ⟨ends, exit⟩ := exitCertificate
  obtain ⟨factor, agrees⟩ := low.factor_of_nested_backward (high.takePrefix k within) cRays nested starts ends
  exact ⟨k, within, low, starts, ends, ⟨factor, agrees⟩, exit⟩

/-- A projection that traverses a whole run has at least one crossing
for each of its rays. -/
theorem RayProjection.length_le_of_forward_endpoints {aLength bLength : Nat}
    {outer : JunctionInterval n aLength} {inner : JunctionInterval n bLength}
    {layout : TunnelWallOrder first word} (route : outer.RayProjection inner layout)
    (starts : route.host 0 = 0) (ends : route.host (Fin.last bLength) = Fin.last aLength) :
    aLength ≤ bLength := by
  let crossings : Fin aLength ↪o Fin bLength := OrderEmbedding.ofStrictMono
    (fun i => (route.forwardCrossing starts ends i).cut)
    (fun _ _ early => RayProjection.ForwardCrossing.order route _ _ early)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective crossings crossings.injective

/-- The opening outer tunnel lies inside its ascent host if the final
descent is too long to fit inside the first, or its opening tunnel
cannot contain the opening tunnel of the first descent. -/
theorem ascent_hosts_opening_east_of_descent_order
    {bLength cLength dLength : Nat}
    (b : JunctionInterval n bLength) (c : JunctionInterval n cLength)
    (d : JunctionInterval n dLength) (layout : TunnelWallOrder first word)
    (marked : 0 < cLength)
    (bRays : ∀ j, (word (b.junction j)).switchWalls = true)
    (cRays : ∀ j, (word (c.junction j)).switchWalls = true)
    (dRays : ∀ j, (word (d.junction j)).switchWalls = true)
    {e u v : Fin n} (eKind : word e = .east) (uKind : word u = .west) (vKind : word v = .east)
    (bStart : b.start = e.val + 1) (bEnd : b.start + bLength = u.val)
    (cStart : c.start = u.val + 1) (cEnd : c.start + cLength = v.val)
    (dStart : d.start = v.val + 1)
    (long : InsideTunnel (wallInterval layout.wallRank e.succ) (wallInterval layout.wallRank v.succ) →
      bLength < dLength)
    (route : c.RayProjection b layout) (ends : route.host (Fin.last bLength) = 0) :
    c.ContainsGap layout (route.host 0) e.castSucc := by
  let t := wallInterval layout.wallRank
  have distinct (j : Fin cLength) : c.junction j ≠ e := by
    intro same
    have pos := congrArg Fin.val same
    change c.start + j.val = e.val at pos
    omega
  by_cases adjacent : ∃ q, c.AdjacentOnSide (e.val % 2) (route.host 0) q
  · exact route.hosts_east_outer_of_incidence cRays eKind bStart distinct adjacent
  have endpoint : route.host 0 = 0 ∨ route.host 0 = Fin.last cLength := by
    by_cases zero : route.host 0 = 0
    · exact Or.inl zero
    by_cases last : route.host 0 = Fin.last cLength
    · exact Or.inr last
    have pos : 0 < (route.host 0).val := Nat.pos_of_ne_zero (fun h => zero (Fin.ext h))
    have before : (route.host 0).val < cLength :=
      lt_of_le_of_ne (Fin.le_last _) (fun h => last (Fin.ext h))
    exact (adjacent (c.exists_adjacent_on_side_of_interior (Nat.mod_lt _ (by decide)) pos before)).elim
  have bFirst : b.gap 0 = e.succ := Fin.ext (by simpa only [gap, Fin.val_zero, Nat.add_zero, Fin.val_succ] using bStart)
  have eTurn : (word e).switchWalls = false := by rw [eKind]; rfl
  have eInside : InsideTunnel (t e.succ) (t e.castSucc) := by
    simpa only [turnInner, turnOuter, eKind, ↓reduceIte] using layout.turn_inner_inside e eTurn
  have hosted : InsideTunnel (t e.succ) (t (c.gap (route.host 0))) := by
    simpa only [ContainsGap, bFirst] using route.contains 0
  have separate : e.castSucc ≠ c.gap (route.host 0) := by
    intro same
    have pos := congrArg Fin.val same
    change e.val = c.start + (route.host 0).val at pos
    omega
  apply (LaminarTunnels.containers_comparable (layout.laminar separate)
    (layout.ordered e.succ).le eInside hosted).resolve_right
  intro wraps
  rcases endpoint with atStart | atEnd
  · let back := route.reverse_traversal
    have backStart : back.host 0 = Fin.last cLength := by
      change (route.host (0 : Fin (bLength + 1)).rev).rev = _
      rw [Fin.rev_zero, ends, Fin.rev_zero]
    have backEnd : back.host (Fin.last bLength) = Fin.last cLength := by
      change (route.host (Fin.last bLength).rev).rev = _
      rw [Fin.rev_last, atStart, Fin.rev_zero]
    have short : back.host (Fin.last bLength) ≠ 0 := by
      rw [backEnd]
      exact fun eq => (Nat.ne_of_gt marked) (congrArg Fin.val eq)
    have cBackEnd : c.reversed.start + cLength = u.rev.val := by
      have := u.isLt
      have := c.fits
      simp only [reversed, Fin.val_rev]
      omega
    have bBackStart : b.reversed.start = u.rev.val + 1 := by
      have := u.isLt
      simp only [reversed, Fin.val_rev]
      omega
    have bBackEnd : b.reversed.start + bLength = e.rev.val := by
      have := e.isLt
      have := b.fits
      simp only [reversed, Fin.val_rev]
      omega
    have revC (j : Fin cLength) : ((word (c.reversed.junction j).rev).reverseTurn).switchWalls = true := by
      rw [reversed_junction, Fin.rev_rev, Junction.switchWalls_reverseTurn]
      exact cRays j.rev
    have revB (j : Fin bLength) : ((word (b.reversed.junction j).rev).reverseTurn).switchWalls = true := by
      rw [reversed_junction, Fin.rev_rev, Junction.switchWalls_reverseTurn]
      exact bRays j.rev
    have inside : InsideTunnel
        (wallInterval layout.reverse.wallRank (c.reversed.gap (back.host (Fin.last bLength))))
        (wallInterval layout.reverse.wallRank e.rev.succ) := by
      simpa only [wallInterval, TunnelWallOrder.reverse, reversed_gap, backEnd, Fin.rev_succ,
        Fin.rev_rev, Fin.rev_last, atStart] using wraps
    exact back.cannot_finish_inside_west_outer revC revB cBackEnd bBackStart bBackEnd
      (by simp [uKind, Junction.reverseTurn]) (by simp [eKind, Junction.reverseTurn])
      backStart short inside
  · let last : Fin cLength := ⟨cLength - 1, by omega⟩
    have sameSide : e.val % 2 = v.val % 2 := by
      by_contra different
      have side : (c.junction last).val % 2 = e.val % 2 := by
        change (c.start + (cLength - 1)) % 2 = _
        omega
      have eq : route.host 0 = last.succ := by
        rw [atEnd]
        exact Fin.ext (by change cLength = cLength - 1 + 1; omega)
      exact adjacent ⟨last.castSucc, last, side, Or.inr ⟨eq, rfl⟩⟩
    have eBefore : e ≠ v := fun eq => by have := congrArg Fin.val eq; omega
    have vTurn : (word v).switchWalls = false := by rw [vKind]; rfl
    have cLast : c.gap (Fin.last cLength) = v.castSucc := Fin.ext cEnd
    have dFirst : d.gap 0 = v.succ := Fin.ext (by simpa only [gap, Fin.val_zero, Nat.add_zero, Fin.val_succ] using dStart)
    have force := layout.same_side_turns_force_inside eBefore sameSide eTurn vTurn
    simp only [turnInner, turnOuter, eKind, vKind, ↓reduceIte] at force
    have begins : d.ContainsGap layout 0 (b.gap 0) := by
      rw [ContainsGap, dFirst, bFirst]
      exact force (by simpa only [atEnd, cLast] using wraps) (by simpa only [atEnd, cLast] using hosted)
    have before : b.start + bLength ≤ v.val := by omega
    obtain ⟨dHosts, dAtStart⟩ := nested_descent_projects_into_ascent c d b layout marked bRays dRays cRays
      uKind vKind bEnd cStart cEnd dStart before route atEnd ends begins
    obtain ⟨k, fits, through, starts, finishes⟩ := reaches_end_of_nested_descent c d b layout marked
      bRays dRays cRays uKind vKind bEnd cStart cEnd dStart before dHosts dAtStart route atEnd ends begins
    have length := through.length_le_of_forward_endpoints starts finishes
    have strict := long (by simpa only [ContainsGap, dFirst, bFirst] using begins)
    omega

/-- A longer final descent forces the ascent host to contain the opening
outer tunnel. -/
theorem ascent_hosts_opening_east_of_long_descent
    {bLength cLength dLength : Nat}
    (b : JunctionInterval n bLength) (c : JunctionInterval n cLength)
    (d : JunctionInterval n dLength) (layout : TunnelWallOrder first word)
    (marked : 0 < cLength) (long : bLength < dLength)
    (bRays : ∀ j, (word (b.junction j)).switchWalls = true)
    (cRays : ∀ j, (word (c.junction j)).switchWalls = true)
    (dRays : ∀ j, (word (d.junction j)).switchWalls = true)
    {e u v : Fin n} (eKind : word e = .east) (uKind : word u = .west) (vKind : word v = .east)
    (bStart : b.start = e.val + 1) (bEnd : b.start + bLength = u.val)
    (cStart : c.start = u.val + 1) (cEnd : c.start + cLength = v.val)
    (dStart : d.start = v.val + 1)
    (route : c.RayProjection b layout) (ends : route.host (Fin.last bLength) = 0) :
    c.ContainsGap layout (route.host 0) e.castSucc :=
  ascent_hosts_opening_east_of_descent_order b c d layout marked bRays cRays dRays eKind uKind vKind
    bStart bEnd cStart cEnd dStart (fun _ => long) route ends

/-- The entry link exposes the first wall against any same-page link
whose endpoints remain inside the specified tunnel. -/
theorem start_wall_clear_of_external_entry {len : Nat}
    (middle : JunctionInterval n len) (layout : TunnelWallOrder first word)
    {entry : Fin n} (starts : middle.start = entry.val+1) (ceiling : Fin (n+1))
    (j : Fin len) (odd : j.val%2 = 1)
    (insideLeft : InsideTunnel (wallInterval layout.wallRank (middle.gap j.castSucc))
      (wallInterval layout.wallRank ceiling))
    (insideRight : InsideTunnel (wallInterval layout.wallRank (middle.gap j.succ))
      (wallInterval layout.wallRank ceiling))
    (outside :
      (layout.wallRank ((word entry).switchWalls,entry.castSucc)).val < (wallInterval layout.wallRank ceiling).1 ∨
        (wallInterval layout.wallRank ceiling).2 < (layout.wallRank ((word entry).switchWalls,entry.castSucc)).val) :
    ∀ a,
      let e := link (middle.letters word) j a
      ¬ BetweenWalls (layout.wallRank (middle.wall e.1)).val
        (layout.wallRank (middle.wall e.2)).val (layout.wallRank (middle.wall (false,0))).val := by
  intro a
  let cut := middle.junction j
  have different : cut ≠ entry := by
    intro eq
    have val := congrArg Fin.val eq
    change middle.start+j.val = entry.val at val
    omega
  have page : cut.val%2 = entry.val%2 := by
    change (middle.start+j.val)%2 = _
    omega
  let b := (word entry).switchWalls
  have keep := layout.same_side_link_between different page a b
  have firstAt : middle.gap 0 = entry.succ := Fin.ext (by simp [JunctionInterval.gap,starts])
  change ¬ BetweenWalls (layout.wallRank (middle.wall (link (middle.letters word) j a).1)).val
    (layout.wallRank (middle.wall (link (middle.letters word) j a).2)).val
      (layout.wallRank (middle.wall (false,0))).val
  rw [show middle.wall (false,0) = (false,entry.succ) from congrArg (Prod.mk false) firstAt]
  have old1 : middle.wall (link (middle.letters word) j a).1 = (a,cut.castSucc) := by
    simp [JunctionInterval.wall,link,cut,middle.gap_castSucc]
  have old2 : middle.wall (link (middle.letters word) j a).2 = (a ^^ (word cut).switchWalls,cut.succ) := by
    simp [JunctionInterval.wall,link,cut,middle.gap_succ,JunctionInterval.letters]
  rw [old1,old2]
  simp only [link,show (word entry).switchWalls = b from rfl,Bool.xor_self] at keep
  apply mt keep.mpr
  have covers (p : Fin (len+1)) (a : Bool)
      (h : InsideTunnel (wallInterval layout.wallRank (middle.gap p)) (wallInterval layout.wallRank ceiling)) :
      (wallInterval layout.wallRank ceiling).1 < (layout.wallRank (a,middle.gap p)).val ∧
      (layout.wallRank (a,middle.gap p)).val < (wallInterval layout.wallRank ceiling).2 := by
    have ordered := layout.ordered (middle.gap p)
    cases a
    · exact ⟨h.1,ordered.trans h.2⟩
    · exact ⟨h.1.trans ordered,h.2⟩
  have left := covers j.castSucc a insideLeft
  have right := covers j.succ (a ^^ (word cut).switchWalls) insideRight
  rw [middle.gap_castSucc] at left
  rw [middle.gap_succ] at right
  rcases outside with low | high
  · rintro (⟨cross,_⟩ | ⟨cross,_⟩)
    · exact (low.trans left.1).not_gt cross
    · exact (low.trans right.1).not_gt cross
  · rintro (⟨_,cross⟩ | ⟨_,cross⟩)
    · exact (right.2.trans high).not_gt cross
    · exact (left.2.trans high).not_gt cross

/-- A backward projection from an external entry to a west turn
matches at first crossings and has zero balance at both ends. -/
theorem backward_projection_match_from_entry_to_west
    {outerLetters floorLetters : List RayMatching.Ray} (layout : TunnelWallOrder first word)
    (outer : JunctionInterval n outerLetters.length) (floor : JunctionInterval n floorLetters.length)
    (readOuter : ∀ j, word (outer.junction j) = (outerLetters.get j).junction)
    (readFloor : ∀ j, word (floor.junction j) = (floorLetters.get j).junction)
    (marked : 0 < outerLetters.length)
    {entry west : Fin n} (westKind : word west = .west)
    (floorStart : floor.start = entry.val + 1) (floorEnd : floor.start + floorLetters.length = west.val)
    (outerStart : outer.start = west.val + 1) (entrySide : entry.val % 2 = (outer.start + outerLetters.length) % 2)
    (outside : (layout.wallRank ((word entry).switchWalls, entry.castSucc)).val <
        (wallInterval layout.wallRank (outer.gap (Fin.last outerLetters.length))).1 ∨
      (wallInterval layout.wallRank (outer.gap (Fin.last outerLetters.length))).2 <
        (layout.wallRank ((word entry).switchWalls, entry.castSucc)).val)
    (route : outer.RayProjection floor layout)
    (starts : route.host 0 = Fin.last outerLetters.length) (ends : route.host (Fin.last floorLetters.length) = 0) :
    ∃ matching : Fin outerLetters.reverse.length ↪o Fin floorLetters.length,
      (∀ i, matching i = (route.firstCrossing starts ends (i.cast List.length_reverse).rev).cut) ∧
      (∀ i, outerLetters.reverse.get i = floorLetters.get (matching i)) ∧
      (∀ i, RayMatching.balance (outerLetters.reverse.take i.val) =
        RayMatching.balance (floorLetters.take (matching i).val)) ∧
      RayMatching.balance floorLetters = RayMatching.balance outerLetters.reverse := by
  have outerRays (j : Fin outerLetters.length) : (word (outer.junction j)).switchWalls = true := by
    rw [readOuter]
    cases outerLetters.get j <;> rfl
  have floorRays (j : Fin floorLetters.length) : (word (floor.junction j)).switchWalls = true := by
    rw [readFloor]
    cases floorLetters.get j <;> rfl
  have startSide : floor.start % 2 = (outer.start + outerLetters.length + 1) % 2 := by omega
  have lengths : floorLetters.length % 2 = outerLetters.length % 2 := by omega
  have outerFirst : outer.gap 0 = west.succ := Fin.ext (by
    simpa only [gap, Fin.val_zero, Nat.add_zero, Fin.val_succ] using outerStart)
  have floorLast : floor.gap (Fin.last floorLetters.length) = west.castSucc := Fin.ext floorEnd
  have turn : (word west).switchWalls = false := by rw [westKind]; rfl
  have phase : tunnelPhase first word (floor.gap 0) =
      tunnelPhase first word (outer.gap (Fin.last outerLetters.length)) := by
    rw [RayProjection.phase_along_ray_run outer outerRays (Fin.last outerLetters.length),
      outerFirst, tunnelPhase_succ, turn, Bool.xor_false, ← floorLast,
      RayProjection.phase_along_ray_run floor floorRays (Fin.last floorLetters.length)]
    simp only [Fin.val_last, lengths, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have free : route.StartWallExposedAt (Fin.last outerLetters.length) := by
    intro j odd atLeft atRight b
    have under (p : Fin (floorLetters.length + 1)) (there : route.host p = Fin.last outerLetters.length) :
        InsideTunnel (wallInterval layout.wallRank (floor.gap p))
          (wallInterval layout.wallRank (outer.gap (Fin.last outerLetters.length))) := by
      simpa only [ContainsGap, there] using route.contains p
    exact start_wall_clear_of_external_entry floor layout floorStart _ j odd
      (under j.castSucc atLeft) (under j.succ atRight) outside b
  obtain ⟨matching, cuts, labels, levels⟩ := RayProjection.backward_projection_match outer floor layout
    readOuter readFloor startSide phase route starts ends free
  have balance := RayProjection.balance_of_backward_projection outer floor layout readOuter readFloor
    marked startSide phase lengths route starts ends free
    (route.flattened_finish_free_at_west westKind floorEnd outerStart ends)
  exact ⟨matching, cuts, labels, levels, by simpa only [RayMatching.balance_reverse] using balance⟩

/-- The floor prefix follows the marked descent at equal phase and sees
an exposed starting wall at the entry to the valley. -/
theorem nested_descent_crossing_match
    {n cLength : Nat} {descentLetters floorLetters : List RayMatching.Ray}
    {first : Bool} {word : Fin n → Junction} (layout : TunnelWallOrder first word)
    (ascent : JunctionInterval n cLength) (descent : JunctionInterval n descentLetters.length)
    (floor : JunctionInterval n floorLetters.length)
    (ascentRays : ∀ j, (word (ascent.junction j)).switchWalls = true)
    (readDescent : ∀ j, word (descent.junction j) = (descentLetters.get j).junction)
    (readFloor : ∀ j, word (floor.junction j) = (floorLetters.get j).junction)
    {entry west east : Fin n} (westKind : word west = .west) (eastKind : word east = .east)
    (fStart : floor.start = entry.val+1) (fEnd : floor.start+floorLetters.length = west.val)
    (cStart : ascent.start = west.val+1) (cEnd : ascent.start+cLength = east.val)
    (dStart : descent.start = east.val+1) (entrySide : entry.val%2 = east.val%2)
    (outside : (layout.wallRank ((word entry).switchWalls,entry.castSucc)).val <
        (wallInterval layout.wallRank east.castSucc).1 ∨
      (wallInterval layout.wallRank east.castSucc).2 <
        (layout.wallRank ((word entry).switchWalls,entry.castSucc)).val)
    (descends : ascent.RayProjection descent layout) (descentAtStart : descends.host 0 = Fin.last cLength)
    {k : Nat} {within : k ≤ floorLetters.length}
    (route : descent.RayProjection (floor.takePrefix k within) layout)
    (start : route.host 0 = 0) (finish : route.host (Fin.last k) = Fin.last descentLetters.length) :
    ∃ matching : Fin descentLetters.length ↪o Fin floorLetters.length,
      (∀ i, matching i = (route.forwardCrossing start finish i).cut.castLE within) ∧
      (∀ i, descentLetters.get i = floorLetters.get (matching i)) ∧
      (∀ i, RayMatching.balance (descentLetters.take i.val) =
        RayMatching.balance (floorLetters.take (matching i).val)) := by
  have floorRays (j : Fin floorLetters.length) : (word (floor.junction j)).switchWalls = true := by
    rw [readFloor]
    cases floorLetters.get j <;> rfl
  have sameStart : descent.start%2 = floor.start%2 := by omega
  have sameLength : floorLetters.length%2 = cLength%2 := by omega
  have floorLast : floor.gap (Fin.last floorLetters.length) = west.castSucc := Fin.ext fEnd
  have ascentFirst : ascent.gap 0 = west.succ := Fin.ext (by simpa [gap] using cStart)
  have ascentLast : ascent.gap (Fin.last cLength) = east.castSucc := Fin.ext cEnd
  have descentFirst : descent.gap 0 = east.succ := Fin.ext (by simpa [gap] using dStart)
  have rise : (word west).switchWalls = false := by rw [westKind]; rfl
  have fall : (word east).switchWalls = false := by rw [eastKind]; rfl
  have phase : tunnelPhase first word (descent.gap 0) = tunnelPhase first word (floor.gap 0) := by
    rw [descentFirst,tunnelPhase_succ,fall,Bool.xor_false,← ascentLast,
      RayProjection.phase_along_ray_run ascent ascentRays (Fin.last cLength),
      ascentFirst,tunnelPhase_succ,rise,Bool.xor_false,← floorLast,
      RayProjection.phase_along_ray_run floor floorRays (Fin.last floorLetters.length)]
    simp only [Fin.val_last,sameLength,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  have upper : InsideTunnel (wallInterval layout.wallRank (descent.gap 0))
      (wallInterval layout.wallRank east.castSucc) := by
    simpa only [ContainsGap,descentAtStart,ascentLast] using descends.contains 0
  apply RayProjection.forward_projection_match descent floor layout readDescent readFloor sameStart phase
    route start finish
  intro j odd atLeft atRight b
  have hosted (p : Fin (k+1)) (atZero : route.host p = 0) :
      InsideTunnel (wallInterval layout.wallRank ((floor.takePrefix k within).gap p))
        (wallInterval layout.wallRank east.castSucc) := by
    have held := route.contains p
    change InsideTunnel (wallInterval layout.wallRank ((floor.takePrefix k within).gap p))
      (wallInterval layout.wallRank (descent.gap (route.host p))) at held
    rw [atZero] at held
    exact ⟨upper.1.trans held.1,held.2.trans upper.2⟩
  exact start_wall_clear_of_external_entry (floor.takePrefix k within) layout fStart east.castSucc j odd
    (hosted j.castSucc atLeft) (hosted j.succ atRight) outside b

/-- If a first crossing into the ascent's next tunnel happens while the
floor follows the descent, it is also a first crossing of the descent. -/
theorem first_crossing_of_composed_projection
    {aLength bLength cLength : Nat} {ascent : JunctionInterval n cLength}
    {descent : JunctionInterval n aLength} {floor : JunctionInterval n bLength}
    {layout : TunnelWallOrder first word}
    (up : ascent.RayProjection descent layout) (high : ascent.RayProjection floor layout)
    {k : Nat} (within : k ≤ bLength) (low : descent.RayProjection (floor.takePrefix k within) layout)
    (start : low.host 0 = 0) (finish : low.host (Fin.last k) = Fin.last aLength)
    (ascentRays : ∀ j, (word (ascent.junction j)).switchWalls = true)
    (sameStart : up.host 0 = high.host 0)
    {i : Fin cLength} (hit : high.FirstCrossing i) (before : hit.cut.val < k) :
    ∃ j, (low.forwardCrossing start finish j).cut.castLE within = hit.cut := by
  let lift := fun p : Fin (k+1) => p.castLE (Nat.succ_le_succ within)
  have agree (p : Fin (k+1)) : up.host (low.host p) = high.host (lift p) := by
    refine (up.comp low).host_eq_of_start (high.takePrefix k within) ascentRays ?_ p
    change up.host (low.host 0) = high.host 0
    rwa [start]
  let cut : Fin k := ⟨hit.cut.val,before⟩
  have src : up.host (low.host cut.castSucc) = i.succ := (agree _).trans hit.source
  have tgt : up.host (low.host cut.succ) = i.castSucc := (agree _).trans hit.target
  have earlier (p : Fin (k+1)) (lt : p.val ≤ cut.val) (same : low.host p = low.host cut.succ) :
      False := by
    have eq := (agree p).symm.trans ((congrArg up.host same).trans tgt)
    have bound := hit.above (lift p) lt
    rw [eq] at bound
    exact (Nat.lt_irrefl _) bound
  rcases low.follows cut with stays | ⟨j,_,⟨source,target⟩ | ⟨source,target⟩⟩
  · exact (earlier cut.castSucc le_rfl stays.symm).elim
  · let pass := low.forwardCrossing start finish j
    have eq : pass.cut = cut := by
      rcases lt_trichotomy pass.cut cut with early | same | late
      · exact (earlier pass.cut.succ early (pass.target.trans target.symm)).elim
      · exact same
      · have n := pass.before cut.succ late
        rw [target] at n
        exact (Nat.not_succ_le_self _) n |>.elim
    exact ⟨j,Fin.ext (congrArg (fun z : Fin k => z.val) eq)⟩
  · let pass := low.forwardCrossing start finish j
    have early : pass.cut < cut := by
      by_contra! late
      have h := pass.before cut.castSucc late
      rw [source] at h
      exact (Nat.not_succ_le_self _) h
    exact (earlier pass.cut.castSucc early.le (pass.source.trans target.symm)).elim

/-- A first crossing in the floor that is retained by the inner match
is a first crossing when read in the inner run itself. -/
theorem first_crossing_in_host_of_composed_projection
    {aLength bLength cLength : Nat} {outer : JunctionInterval n cLength}
    {inner : JunctionInterval n aLength} {floor : JunctionInterval n bLength}
    {layout : TunnelWallOrder first word}
    (up : outer.RayProjection inner layout) (high : outer.RayProjection floor layout)
    {k : Nat} (within : k ≤ bLength) (low : inner.RayProjection (floor.takePrefix k within) layout)
    (starts : low.host 0 = 0) (ends : low.host (Fin.last k) = Fin.last aLength)
    (outerRays : ∀ j, (word (outer.junction j)).switchWalls = true)
    (sameStart : up.host 0 = high.host 0)
    {i : Fin cLength} (hit : high.FirstCrossing i)
    {j : Fin aLength} (retained : (low.forwardCrossing starts ends j).cut.castLE within = hit.cut) :
    ∃ first : up.FirstCrossing i, first.cut = j := by
  let step := low.forwardCrossing starts ends j
  let lift := fun p : Fin (k + 1) => p.castLE (Nat.succ_le_succ within)
  have agree (p : Fin (k + 1)) : up.host (low.host p) = high.host (lift p) :=
    (up.comp low).host_eq_of_start (high.takePrefix k within) outerRays
      (by change up.host (low.host 0) = high.host 0; rw [starts, sameStart]) p
  have source : up.host j.castSucc = i.succ := by
    rw [← step.source, agree]
    exact (congrArg high.host (Fin.ext (congrArg (fun p : Fin bLength => p.val) retained))).trans hit.source
  have target : up.host j.succ = i.castSucc := by
    rw [← step.target, agree]
    exact (congrArg high.host (Fin.ext (congrArg (fun p : Fin bLength => p.val + 1) retained))).trans hit.target
  have above (p : Fin (aLength + 1)) (prior : p.val ≤ j.val) : i.val < (up.host p).val := by
    have visited : ∃ q : Fin (k + 1), q.val ≤ step.cut.val ∧ low.host q = p := by
      by_cases zero : p = 0
      · exact ⟨0, Nat.zero_le _, starts.trans zero.symm⟩
      let earlier : Fin aLength := ⟨p.val - 1, by have := p.isLt; omega⟩
      let pass := low.forwardCrossing starts ends earlier
      have small : earlier < j := by
        have positive := Nat.pos_of_ne_zero (fun h => zero (Fin.ext h))
        change p.val - 1 < j.val
        omega
      have time : pass.cut < step.cut := RayProjection.ForwardCrossing.order low _ _ small
      have slot : earlier.succ = p := Fin.ext (by
        have positive := Nat.pos_of_ne_zero (fun h => zero (Fin.ext h))
        change p.val - 1 + 1 = p.val
        omega)
      exact ⟨pass.cut.succ, time, pass.target.trans slot⟩
    obtain ⟨q, before, place⟩ := visited
    rw [← place, agree]
    exact hit.above (lift q) (by
      change q.val ≤ hit.cut.val
      rw [← retained]
      exact before)
  have stepSide := step.side
  change (inner.junction j).val % 2 =
    ((floor.takePrefix k within).junction step.cut).val % 2 at stepSide
  have cutVal : ((floor.takePrefix k within).junction step.cut).val = (floor.junction hit.cut).val := by
    change floor.start + step.cut.val = floor.start + hit.cut.val
    exact congrArg (floor.start + ·) (congrArg Fin.val retained)
  exact ⟨⟨j, above, source, target, hit.side.trans (cutVal ▸ stepSide).symm⟩, rfl⟩

/-- A first passage through the higher host during a nested backward
projection is also a first backward passage of the inner host. -/
theorem first_crossing_of_composed_backward_projection
    {aLength bLength cLength : Nat} {ascent : JunctionInterval n cLength}
    {descent : JunctionInterval n aLength} {floor : JunctionInterval n bLength}
    {layout : TunnelWallOrder first word}
    (up : ascent.RayProjection descent layout) (high : ascent.RayProjection floor layout)
    {k : Nat} (within : k ≤ bLength) (low : descent.RayProjection (floor.takePrefix k within) layout)
    (start : low.host 0 = Fin.last aLength) (finish : low.host (Fin.last k) = 0)
    (ascentRays : ∀ j, (word (ascent.junction j)).switchWalls = true)
    (sameStart : up.host (Fin.last aLength) = high.host 0)
    {i : Fin cLength} (hit : high.FirstCrossing i) (before : hit.cut.val < k) :
    ∃ j, (low.firstCrossing start finish j).cut.castLE within = hit.cut := by
  let lift := fun p : Fin (k + 1) => p.castLE (Nat.succ_le_succ within)
  have agree (p : Fin (k + 1)) : up.host (low.host p) = high.host (lift p) :=
    (up.comp low).host_eq_of_start (high.takePrefix k within) ascentRays
      (by change up.host (low.host 0) = high.host 0; rw [start, sameStart]) p
  let cut : Fin k := ⟨hit.cut.val, before⟩
  have tgt : up.host (low.host cut.succ) = i.castSucc := (agree _).trans hit.target
  have earlier (p : Fin (k + 1)) (lt : p.val ≤ cut.val) (same : low.host p = low.host cut.succ) :
      False := by
    have eq := (agree p).symm.trans ((congrArg up.host same).trans tgt)
    have bound := hit.above (lift p) lt
    rw [eq] at bound
    exact (Nat.lt_irrefl _) bound
  rcases low.follows cut with stays | ⟨j, _, ⟨source, target⟩ | ⟨source, target⟩⟩
  · exact (earlier cut.castSucc le_rfl stays.symm).elim
  · let pass := low.firstCrossing start finish j
    have early : pass.cut < cut := by
      by_contra! late
      have h := pass.above cut.castSucc late
      rw [source] at h
      exact (Nat.lt_irrefl _) h
    exact (earlier pass.cut.castSucc early.le (pass.source.trans target.symm)).elim
  · let pass := low.firstCrossing start finish j
    have eq : pass.cut = cut := by
      rcases lt_trichotomy pass.cut cut with early | same | late
      · exact (earlier pass.cut.succ early (pass.target.trans target.symm)).elim
      · exact same
      · have h := pass.above cut.succ late
        rw [target] at h
        exact ((Nat.lt_irrefl _) h).elim
    exact ⟨j, Fin.ext (congrArg (fun z : Fin k => z.val) eq)⟩

/-- A floor crossing retained through the first descent, in the suffix
hosted by the opening, is retained through the opening as well. -/
theorem first_crossing_in_nested_opening
    {aLength bLength cLength dLength : Nat}
    {opening : JunctionInterval n aLength} {descent : JunctionInterval n bLength}
    {ascent : JunctionInterval n cLength} {floor : JunctionInterval n dLength}
    {layout : TunnelWallOrder first word}
    (onAscent : ascent.RayProjection descent layout) (high : ascent.RayProjection floor layout)
    {dCut : Nat} (dWithin : dCut ≤ dLength)
    (onDescent : descent.RayProjection (floor.takePrefix dCut dWithin) layout)
    (dStarts : onDescent.host 0 = 0) (dEnds : onDescent.host (Fin.last dCut) = Fin.last bLength)
    (ascentRays : ∀ j, (word (ascent.junction j)).switchWalls = true)
    (dAgrees : onAscent.host 0 = high.host 0)
    {bCut : Nat} (bWithin : bCut ≤ bLength)
    (onOpening : opening.RayProjection (descent.takeSuffix bCut bWithin) layout)
    (bStarts : onOpening.host 0 = Fin.last aLength) (bEnds : onOpening.host (Fin.last bCut) = 0)
    (openingOnAscent : ascent.RayProjection opening layout)
    (bAgrees : openingOnAscent.host (Fin.last aLength) = (onAscent.takeSuffix bCut bWithin).host 0)
    {i : Fin cLength} (hit : high.FirstCrossing i) {j : Fin bLength}
    (retained : (onDescent.forwardCrossing dStarts dEnds j).cut.castLE dWithin = hit.cut)
    (underOpening : bLength - bCut ≤ j.val) :
    ∃ a, bLength - bCut + (onOpening.firstCrossing bStarts bEnds a).cut.val = j.val := by
  obtain ⟨inside, atJ⟩ := first_crossing_in_host_of_composed_projection onAscent high dWithin onDescent
    dStarts dEnds ascentRays dAgrees hit retained
  rw [← atJ] at underOpening
  obtain ⟨inSuffix, found⟩ := inside.takeSuffix bWithin underOpening
  have before := inSuffix.cut.isLt
  obtain ⟨a, used⟩ := first_crossing_of_composed_backward_projection openingOnAscent
    (onAscent.takeSuffix bCut bWithin) le_rfl onOpening bStarts bEnds ascentRays bAgrees inSuffix before
  refine ⟨a, ?_⟩
  rwa [show (onOpening.firstCrossing bStarts bEnds a).cut.val = inSuffix.cut.val from congrArg Fin.val used, ← atJ]

/-- The two marked crossings in a nested valley, retaining their cut
indices in the original wall order. -/
structure NestedValleyCrossings
    {ascentLetters descentLetters floorLetters : List RayMatching.Ray}
    {layout : TunnelWallOrder first word}
    {ascent : JunctionInterval n ascentLetters.length} {descent : JunctionInterval n descentLetters.length}
    {floor : JunctionInterval n floorLetters.length}
    (floorHosts : ascent.RayProjection floor layout)
    (starts : floorHosts.host 0 = Fin.last ascentLetters.length)
    (finishes : floorHosts.host (Fin.last floorLetters.length) = 0) where
  descentHosts : ascent.RayProjection descent layout
  descentBegins : descentHosts.host 0 = Fin.last ascentLetters.length
  count : Nat
  within : count ≤ floorLetters.length
  throughDescent : descent.RayProjection (floor.takePrefix count within) layout
  atStart : throughDescent.host 0 = 0
  atEnd : throughDescent.host (Fin.last count) = Fin.last descentLetters.length
  descentMatch : Fin descentLetters.length ↪o Fin floorLetters.length
  ascentMatch : Fin ascentLetters.reverse.length ↪o Fin floorLetters.length
  descentCuts : ∀ i, descentMatch i = (throughDescent.forwardCrossing atStart atEnd i).cut.castLE within
  ascentCuts : ∀ i, ascentMatch i = (floorHosts.firstCrossing starts finishes (i.cast List.length_reverse).rev).cut
  descentLabels : ∀ i, descentLetters.get i = floorLetters.get (descentMatch i)
  ascentLabels : ∀ i, ascentLetters.reverse.get i = floorLetters.get (ascentMatch i)
  descentLevels : ∀ i, RayMatching.balance (descentLetters.take i.val) =
    RayMatching.balance (floorLetters.take (descentMatch i).val)
  ascentLevels : ∀ i, RayMatching.balance (ascentLetters.reverse.take i.val) =
    RayMatching.balance (floorLetters.take (ascentMatch i).val)
  balance : RayMatching.balance floorLetters = RayMatching.balance ascentLetters.reverse

/-- Extract the lower and upper matches before replacing any of their rays. -/
theorem nested_valley_crossings_of_projection
    {ascentLetters descentLetters floorLetters : List RayMatching.Ray}
    (layout : TunnelWallOrder first word)
    (ascent : JunctionInterval n ascentLetters.length) (descent : JunctionInterval n descentLetters.length)
    (floor : JunctionInterval n floorLetters.length)
    (readAscent : ∀ j, word (ascent.junction j) = (ascentLetters.get j).junction)
    (readDescent : ∀ j, word (descent.junction j) = (descentLetters.get j).junction)
    (readFloor : ∀ j, word (floor.junction j) = (floorLetters.get j).junction)
    (ascentMarked : 0 < ascentLetters.length)
    {entry west east : Fin n} (westKind : word west = .west) (eastKind : word east = .east)
    (fStart : floor.start = entry.val+1) (fEnd : floor.start+floorLetters.length = west.val)
    (cStart : ascent.start = west.val+1) (cEnd : ascent.start+ascentLetters.length = east.val)
    (dStart : descent.start = east.val+1) (entrySide : entry.val%2 = east.val%2)
    (outside : (layout.wallRank ((word entry).switchWalls,entry.castSucc)).val <
        (wallInterval layout.wallRank east.castSucc).1 ∨
      (wallInterval layout.wallRank east.castSucc).2 <
        (layout.wallRank ((word entry).switchWalls,entry.castSucc)).val)
    (floorHosts : ascent.RayProjection floor layout)
    (starts : floorHosts.host 0 = Fin.last ascentLetters.length)
    (finishes : floorHosts.host (Fin.last floorLetters.length) = 0)
    (entryInside : InsideTunnel (wallInterval layout.wallRank entry.succ)
      (wallInterval layout.wallRank east.succ)) :
    Nonempty (NestedValleyCrossings (descentLetters := descentLetters) (descent := descent) floorHosts starts finishes) := by
  have readRays {rs : List RayMatching.Ray} {run : JunctionInterval n rs.length}
      (reads : ∀ j, word (run.junction j) = (rs.get j).junction) (j : Fin rs.length) :
      (word (run.junction j)).switchWalls = true := by
    rw [reads]
    cases rs.get j <;> rfl
  have ascentRays := readRays readAscent
  have descentRays := readRays readDescent
  have floorRays := readRays readFloor
  have before : floor.start+floorLetters.length ≤ east.val := by omega
  have entryGap : floor.gap 0 = entry.succ := Fin.ext (by simpa [gap] using fStart)
  have descentFirst : descent.gap 0 = east.succ := Fin.ext (by simpa [gap] using dStart)
  have begins : descent.ContainsGap layout 0 (floor.gap 0) := by
    simpa only [ContainsGap,entryGap,descentFirst] using entryInside
  obtain ⟨descentHosts,descentBegins⟩ := nested_descent_projects_into_ascent ascent descent floor layout
    ascentMarked floorRays descentRays ascentRays westKind eastKind fEnd cStart cEnd dStart before
    floorHosts starts finishes begins
  obtain ⟨k,within,throughDescent,atStart,atEnd⟩ := reaches_end_of_nested_descent ascent descent floor layout
    ascentMarked floorRays descentRays ascentRays westKind eastKind fEnd cStart cEnd dStart before
    descentHosts descentBegins floorHosts starts finishes begins
  obtain ⟨dMatch,dCuts,dLabels,dLevels⟩ := nested_descent_crossing_match layout ascent descent floor
    ascentRays readDescent readFloor westKind eastKind fStart fEnd cStart cEnd dStart entrySide outside
    descentHosts descentBegins throughDescent atStart atEnd
  obtain ⟨cMatch, cCuts, cLabels, cLevels, total⟩ := backward_projection_match_from_entry_to_west
    layout ascent floor readAscent readFloor ascentMarked westKind fStart fEnd cStart
    (by rw [cEnd]; exact entrySide)
    (by simpa only [show ascent.gap (Fin.last ascentLetters.length) = east.castSucc from Fin.ext cEnd]
      using outside) floorHosts starts finishes
  exact ⟨⟨descentHosts, descentBegins, k, within, throughDescent, atStart, atEnd,
    dMatch, cMatch, dCuts, cCuts, dLabels, cLabels, dLevels, cLevels, total⟩⟩

/-- The two compatible matches obtained by removing the floor rays
covered by the final descent. -/
theorem NestedValleyCrossings.arrangable
    {ascentLetters descentLetters floorLetters : List RayMatching.Ray}
    {layout : TunnelWallOrder first word}
    {ascent : JunctionInterval n ascentLetters.length} {descent : JunctionInterval n descentLetters.length}
    {floor : JunctionInterval n floorLetters.length}
    {floorHosts : ascent.RayProjection floor layout}
    {starts : floorHosts.host 0 = Fin.last ascentLetters.length}
    {finishes : floorHosts.host (Fin.last floorLetters.length) = 0}
    (data : NestedValleyCrossings (descent := descent) floorHosts starts finishes)
    (ascentRays : ∀ j, (word (ascent.junction j)).switchWalls = true)
    (descentMarked : 0 < descentLetters.length) :
    ∃ u v, floorLetters = u ++ v ∧ RayMatching.Arrangable 0 0 descentLetters u ∧
      RayMatching.Arrangable 0 0 ascentLetters.reverse (descentLetters ++ v) := by
  apply RayMatching.arrangable_of_compressed_prefix data.descentMatch data.ascentMatch
    data.descentLabels data.ascentLabels data.descentLevels data.ascentLevels descentMarked data.balance
  intro i early
  let cut := floorHosts.firstCrossing starts finishes (i.cast List.length_reverse).rev
  have fits : cut.cut.val < data.count := by
    rw [data.ascentCuts i, data.descentCuts] at early
    exact early.trans_lt ((data.throughDescent.forwardCrossing data.atStart data.atEnd _).cut.isLt)
  obtain ⟨j, atCut⟩ := first_crossing_of_composed_projection data.descentHosts floorHosts data.within
    data.throughDescent data.atStart data.atEnd ascentRays (data.descentBegins.trans starts.symm) cut fits
  exact ⟨j, (data.descentCuts j).trans (atCut.trans (data.ascentCuts i).symm)⟩


/-- Keep the ray matches of a nested entry, including the unmatched
prefix of the floor. -/
theorem NestedValleyEntry.arrangable
    {descentLength : Nat} {floorLetters ascentLetters descentLetters : List RayMatching.Ray}
    {floor : JunctionInterval n floorLength} {ascent : JunctionInterval n ascentLength}
    {descent : JunctionInterval n descentLength} {layout : TunnelWallOrder first word}
    {west east : Fin n} (nested : NestedValleyEntry floor ascent layout east)
    (floorSize : floorLetters.length = floorLength) (ascentSize : ascentLetters.length = ascentLength)
    (descentSize : descentLetters.length = descentLength)
    (readFloor : ∀ j, word (floor.junction j) = (floorLetters.get (j.cast floorSize.symm)).junction)
    (readAscent : ∀ j, word (ascent.junction j) = (ascentLetters.get (j.cast ascentSize.symm)).junction)
    (readDescent : ∀ j, word (descent.junction j) = (descentLetters.get (j.cast descentSize.symm)).junction)
    (ascentMarked : 0 < ascentLength) (descentMarked : 0 < descentLength)
    (westKind : word west = .west) (eastKind : word east = .east)
    (floorEnd : floor.start + floorLength = west.val)
    (ascentStart : ascent.start = west.val + 1) (ascentEnd : ascent.start + ascentLength = east.val)
    (descentStart : descent.start = east.val + 1) :
    ∃ pre under beyond, floorLetters = pre ++ (under ++ beyond) ∧
      RayMatching.Arrangable 0 0 descentLetters under ∧
      RayMatching.Arrangable 0 0 ascentLetters.reverse (descentLetters ++ beyond) := by
  subst floorLength ascentLength descentLength
  obtain ⟨k, within, route, starts, finishes, entry, atEntry, side, inside, outside⟩ := nested
  let skip := floorLetters.length - k
  have suffixSize : (floorLetters.drop skip).length = k := by rw [List.length_drop]; omega
  generalize tailEq : floorLetters.drop skip = tail at suffixSize
  subst k
  let suffix := floor.takeSuffix tail.length within
  have readSuffix (i : Fin tail.length) : word (suffix.junction i) = (tail.get i).junction := by
    let j : Fin floorLetters.length := ⟨skip + i.val, by have := i.isLt; omega⟩
    have same : suffix.junction i = floor.junction j := Fin.ext (Nat.add_assoc _ _ _)
    rw [same, readFloor]
    simp only [j, Fin.cast_eq_self, List.get_eq_getElem, List.getElem_of_eq tailEq.symm, List.getElem_drop]
  have suffixEnd : suffix.start + tail.length = west.val := by
    change floor.start + (floorLetters.length - tail.length) + tail.length = west.val
    omega
  obtain ⟨crossings⟩ := nested_valley_crossings_of_projection layout ascent descent suffix
    (by simpa only [Fin.cast_eq_self] using readAscent) (by simpa only [Fin.cast_eq_self] using readDescent)
    readSuffix ascentMarked westKind eastKind atEntry suffixEnd ascentStart ascentEnd descentStart
    side outside route starts finishes inside
  have rays (j : Fin ascentLetters.length) : (word (ascent.junction j)).switchWalls = true := by
    rw [readAscent]
    cases ascentLetters.get (j.cast rfl) <;> rfl
  obtain ⟨under, beyond, read, fitDescent, fitAscent⟩ := crossings.arrangable rays descentMarked
  refine ⟨floorLetters.take skip, under, beyond, ?_, fitDescent, fitAscent⟩
  rw [← read, ← tailEq, List.take_append_drop]

/-- The nested routes give the two balanced matches that the solver
checks at the asymmetrical pair of turns. -/
theorem arrangable_of_nested_valley_projection
    {ascentLetters descentLetters floorLetters : List RayMatching.Ray}
    (layout : TunnelWallOrder first word)
    (ascent : JunctionInterval n ascentLetters.length) (descent : JunctionInterval n descentLetters.length)
    (floor : JunctionInterval n floorLetters.length)
    (readAscent : ∀ j, word (ascent.junction j) = (ascentLetters.get j).junction)
    (readDescent : ∀ j, word (descent.junction j) = (descentLetters.get j).junction)
    (readFloor : ∀ j, word (floor.junction j) = (floorLetters.get j).junction)
    (ascentMarked : 0 < ascentLetters.length) (descentMarked : 0 < descentLetters.length)
    {entry west east : Fin n} (westKind : word west = .west) (eastKind : word east = .east)
    (fStart : floor.start = entry.val+1) (fEnd : floor.start+floorLetters.length = west.val)
    (cStart : ascent.start = west.val+1) (cEnd : ascent.start+ascentLetters.length = east.val)
    (dStart : descent.start = east.val+1) (entrySide : entry.val%2 = east.val%2)
    (outside : (layout.wallRank ((word entry).switchWalls,entry.castSucc)).val <
        (wallInterval layout.wallRank east.castSucc).1 ∨
      (wallInterval layout.wallRank east.castSucc).2 <
        (layout.wallRank ((word entry).switchWalls,entry.castSucc)).val)
    (floorHosts : ascent.RayProjection floor layout)
    (starts : floorHosts.host 0 = Fin.last ascentLetters.length)
    (finishes : floorHosts.host (Fin.last floorLetters.length) = 0)
    (entryInside : InsideTunnel (wallInterval layout.wallRank entry.succ)
      (wallInterval layout.wallRank east.succ)) :
    ∃ u v, floorLetters = u ++ v ∧ RayMatching.Arrangable 0 0 descentLetters u ∧
      RayMatching.Arrangable 0 0 ascentLetters.reverse (descentLetters ++ v) := by
  obtain ⟨data⟩ := nested_valley_crossings_of_projection layout ascent descent floor readAscent readDescent
    readFloor ascentMarked westKind eastKind fStart fEnd cStart cEnd dStart entrySide outside
    floorHosts starts finishes entryInside
  have ascentRays (j : Fin ascentLetters.length) : (word (ascent.junction j)).switchWalls = true := by
    rw [readAscent]
    cases ascentLetters.get j <;> rfl
  exact data.arrangable ascentRays descentMarked

/-- Combine the two nested ray compressions using the cut indices of
the original floor match. -/
theorem arrangable_of_nested_valley_with_opening
    {openingLetters ascentLetters descentLetters floorLetters beforeB underA : List RayMatching.Ray}
    {layout : TunnelWallOrder first word}
    {opening : JunctionInterval n openingLetters.length} {ascent : JunctionInterval n ascentLetters.length}
    {descent : JunctionInterval n descentLetters.length} {floor : JunctionInterval n floorLetters.length}
    {floorHosts : ascent.RayProjection floor layout}
    {starts : floorHosts.host 0 = Fin.last ascentLetters.length}
    {finishes : floorHosts.host (Fin.last floorLetters.length) = 0}
    (data : NestedValleyCrossings (descent := descent) floorHosts starts finishes)
    (ascentRays : ∀ j, (word (ascent.junction j)).switchWalls = true)
    (descentMarked : 0 < descentLetters.length) (openingMarked : 0 < openingLetters.reverse.length)
    (readB : descentLetters = beforeB ++ underA) (within : underA.length ≤ descentLetters.length)
    (onOpening : opening.RayProjection (descent.takeSuffix underA.length within) layout)
    (openStart : onOpening.host 0 = Fin.last openingLetters.length)
    (openEnd : onOpening.host (Fin.last underA.length) = 0)
    (openingOnAscent : ascent.RayProjection opening layout)
    (agrees : openingOnAscent.host (Fin.last openingLetters.length) =
      (data.descentHosts.takeSuffix underA.length within).host 0)
    (openingMatch : Fin openingLetters.reverse.length ↪o Fin underA.length)
    (openingCuts : ∀ i, openingMatch i =
      (onOpening.firstCrossing openStart openEnd (i.cast List.length_reverse).rev).cut)
    (openingLabels : ∀ i, openingLetters.reverse.get i = underA.get (openingMatch i))
    (openingLevels : ∀ i, RayMatching.balance (openingLetters.reverse.take i.val) =
      RayMatching.balance (underA.take (openingMatch i).val))
    (openingBalance : RayMatching.balance underA = RayMatching.balance openingLetters.reverse) :
    ∃ floorUnder floorBeyond, floorLetters = floorUnder ++ floorBeyond ∧
      RayMatching.Arrangable 0 0 descentLetters floorUnder ∧
      RayMatching.Arrangable 0 0 openingLetters.reverse underA ∧
      RayMatching.Arrangable 0 0 ascentLetters.reverse (beforeB ++ openingLetters.reverse ++ floorBeyond) := by
  let last : Fin descentLetters.length := ⟨descentLetters.length - 1, by omega⟩
  let k := (data.descentMatch last).val + 1
  let beyond := floorLetters.drop k
  have chosenB (i : Fin descentLetters.length) : (data.descentMatch i).val < k := by
    have le : i ≤ last := by change i.val ≤ descentLetters.length - 1; have := i.isLt; omega
    exact Nat.lt_succ_of_le (data.descentMatch.monotone le)
  have retainedD (i : Fin ascentLetters.reverse.length) (before : (data.ascentMatch i).val < k) :
      ∃ j, data.descentMatch j = data.ascentMatch i := by
    let hit := floorHosts.firstCrossing starts finishes (i.cast List.length_reverse).rev
    have inRange : hit.cut.val < data.count := by
      have early : (data.ascentMatch i).val ≤ (data.descentMatch last).val :=
        Nat.le_of_lt_succ before
      rw [data.ascentCuts i, data.descentCuts last] at early
      exact early.trans_lt (data.throughDescent.forwardCrossing data.atStart data.atEnd last).cut.isLt
    obtain ⟨j, atCut⟩ := first_crossing_of_composed_projection data.descentHosts floorHosts data.within
      data.throughDescent data.atStart data.atEnd ascentRays (data.descentBegins.trans starts.symm) hit inRange
    exact ⟨j, (data.descentCuts j).trans (atCut.trans (data.ascentCuts i).symm)⟩
  obtain ⟨fitD, ascentMatch, labels, levels, total, origin⟩ :=
    RayMatching.annotated_match_of_compressed_prefix k data.descentMatch data.ascentMatch
      data.descentLabels data.ascentLabels data.descentLevels data.ascentLevels
      (data.descentMatch last).isLt chosenB
      (RayMatching.balance_through_last_match data.descentMatch data.descentLabels data.descentLevels descentMarked)
      data.balance retainedD
  have whole : descentLetters ++ beyond = beforeB ++ (underA ++ beyond) := by
    rw [readB, List.append_assoc]
  have beforeLen : descentLetters.length - underA.length = beforeB.length := by
    have z := congrArg List.length readB
    simp only [List.length_append] at z
    omega
  let upper := ascentMatch.trans (Fin.castOrderIso (congrArg List.length whole)).toOrderEmbedding
  have upperLabels (i : Fin ascentLetters.reverse.length) :
      ascentLetters.reverse.get i = (beforeB ++ (underA ++ beyond)).get (upper i) := by
    have castGet {x y : List RayMatching.Ray} (eq : x = y) (j : Fin x.length) :
        x.get j = y.get (j.cast (congrArg List.length eq)) := by subst y; rfl
    exact (labels i).trans (castGet whole (ascentMatch i))
  have upperLevels (i : Fin ascentLetters.reverse.length) :
      RayMatching.balance (ascentLetters.reverse.take i.val) =
        RayMatching.balance ((beforeB ++ (underA ++ beyond)).take (upper i).val) := by
    change _ = RayMatching.balance ((beforeB ++ (underA ++ beyond)).take (ascentMatch i).val)
    rw [← whole]
    exact levels i
  have underLe : underA.length ≤ (underA ++ beyond).length := by simp
  let lower := openingMatch.trans (Fin.castLEOrderEmb underLe)
  have lowerLabels (i : Fin openingLetters.reverse.length) :
      openingLetters.reverse.get i = (underA ++ beyond).get (lower i) := by
    rw [openingLabels]
    simp only [List.get_eq_getElem]
    exact (List.getElem_append_left (openingMatch i).isLt).symm
  have lowerLevels (i : Fin openingLetters.reverse.length) :
      RayMatching.balance (openingLetters.reverse.take i.val) =
        RayMatching.balance ((underA ++ beyond).take (lower i).val) := by
    change _ = RayMatching.balance ((underA ++ beyond).take (openingMatch i).val)
    rw [List.take_append_of_le_length (openingMatch i).isLt.le]
    exact openingLevels i
  have survives (i : Fin ascentLetters.reverse.length)
      (past : beforeB.length ≤ (upper i).val) (withinB : (upper i).val < beforeB.length + underA.length) :
      ∃ a, beforeB.length + (lower a).val = (upper i).val := by
    have bound : (ascentMatch i).val < descentLetters.length := by
      change (ascentMatch i).val < beforeB.length + underA.length at withinB
      simpa only [readB, List.length_append] using withinB
    obtain ⟨j, atB, fromFloor⟩ := origin i bound
    let hit := floorHosts.firstCrossing starts finishes (i.cast List.length_reverse).rev
    have retained := (data.descentCuts j).symm.trans (fromFloor.trans (data.ascentCuts i))
    change beforeB.length ≤ (ascentMatch i).val at past
    have after : descentLetters.length - underA.length ≤ j.val := by rw [beforeLen, ← atB]; exact past
    obtain ⟨a, retainedA⟩ := first_crossing_in_nested_opening data.descentHosts floorHosts data.within
      data.throughDescent data.atStart data.atEnd ascentRays (data.descentBegins.trans starts.symm)
      within onOpening openStart openEnd openingOnAscent agrees hit retained after
    let p : Fin openingLetters.reverse.length := a.rev.cast List.length_reverse.symm
    have index : (p.cast List.length_reverse).rev = a := by simp [p]
    refine ⟨p, ?_⟩
    change beforeB.length + (openingMatch p).val = (ascentMatch i).val
    rw [openingCuts p, index, atB, ← beforeLen]
    exact retainedA
  obtain ⟨fitA, fitC⟩ := RayMatching.arrangable_of_compressed_block_at underA.length lower upper
    lowerLabels upperLabels lowerLevels upperLevels openingMarked underLe
    (fun i => (openingMatch i).isLt) (by rwa [List.take_append_of_le_length le_rfl, List.take_length])
    (by rwa [← whole]) survives
  rw [List.take_append_of_le_length le_rfl, List.take_length] at fitA
  simp only [List.drop_append, List.drop_length, Nat.sub_self, List.drop_zero, List.nil_append] at fitC
  exact ⟨floorLetters.take k, beyond, (List.take_append_drop _ _).symm, fitD, fitA, fitC⟩

/-- In the reversed stack of a terminally exposed word, the nested
opening supplies the third compatible match. -/
theorem arrangable_of_nested_valley_of_opening_inside
    {openingLetters ascentLetters descentLetters floorLetters : List RayMatching.Ray}
    {layout : TunnelWallOrder first word}
    (opening : JunctionInterval n openingLetters.length)
    {ascent : JunctionInterval n ascentLetters.length} {descent : JunctionInterval n descentLetters.length}
    {floor : JunctionInterval n floorLetters.length}
    {floorHosts : ascent.RayProjection floor layout}
    {starts : floorHosts.host 0 = Fin.last ascentLetters.length}
    {finishes : floorHosts.host (Fin.last floorLetters.length) = 0}
    (data : NestedValleyCrossings (descent := descent) floorHosts starts finishes)
    (readOpening : ∀ j, word (opening.junction j) = (openingLetters.get j).junction)
    (readDescent : ∀ j, word (descent.junction j) = (descentLetters.get j).junction)
    (ascentRays : ∀ j, (word (ascent.junction j)).switchWalls = true)
    (openingMarked : 0 < openingLetters.length) (descentMarked : 0 < descentLetters.length)
    {east west : Fin n} (eastKind : word east = .east) (westKind : word west = .west)
    (ascentEnd : ascent.start + ascentLetters.length = east.val) (descentStart : descent.start = east.val + 1)
    (descentEnd : descent.start + descentLetters.length = west.val) (openingStart : opening.start = west.val + 1)
    (inside : ascent.ContainsGap layout (data.descentHosts.host (Fin.last descentLetters.length)) west.succ) :
    ∃ beforeB underA floorUnder floorBeyond,
      descentLetters = beforeB ++ underA ∧ floorLetters = floorUnder ++ floorBeyond ∧
      RayMatching.Arrangable 0 0 openingLetters.reverse underA ∧
      RayMatching.Arrangable 0 0 descentLetters floorUnder ∧
      RayMatching.Arrangable 0 0 ascentLetters.reverse (beforeB ++ openingLetters.reverse ++ floorBeyond) := by
  let ar := opening.reversed
  let br := descent.reversed
  let cr := ascent.reversed
  have eKind : (word west.rev.rev).reverseTurn = .east := by simp [westKind, Junction.reverseTurn]
  have uKind : (word east.rev.rev).reverseTurn = .west := by simp [eastKind, Junction.reverseTurn]
  have aRays (j : Fin openingLetters.length) :
      (word (ar.junction j).rev).reverseTurn.switchWalls = true := by
    change (word (opening.reversed.junction j).rev).reverseTurn.switchWalls = true
    rw [reversed_junction, Fin.rev_rev, Junction.switchWalls_reverseTurn, readOpening]
    cases openingLetters.get j.rev <;> rfl
  have bRays (j : Fin descentLetters.length) :
      (word (br.junction j).rev).reverseTurn.switchWalls = true := by
    change (word (descent.reversed.junction j).rev).reverseTurn.switchWalls = true
    rw [reversed_junction, Fin.rev_rev, Junction.switchWalls_reverseTurn, readDescent]
    cases descentLetters.get j.rev <;> rfl
  have cRays (j : Fin ascentLetters.length) :
      (word (cr.junction j).rev).reverseTurn.switchWalls = true := by
    change (word (ascent.reversed.junction j).rev).reverseTurn.switchWalls = true
    rw [reversed_junction, Fin.rev_rev, Junction.switchWalls_reverseTurn]
    exact ascentRays j.rev
  have aEnd : ar.start + openingLetters.length = west.rev.val := by
    have wBound := west.isLt
    have aBound := opening.fits
    simp only [ar, reversed, Fin.val_rev]
    omega
  have bBeg : br.start = west.rev.val + 1 := by
    have wBound := west.isLt
    simp only [br, reversed, Fin.val_rev]
    omega
  have bEnd : br.start + descentLetters.length = east.rev.val := by
    have eBound := east.isLt
    have bBound := descent.fits
    simp only [br, reversed, Fin.val_rev]
    omega
  have cBeg : cr.start = east.rev.val + 1 := by
    have eBound := east.isLt
    simp only [cr, reversed, Fin.val_rev]
    omega
  let high := data.descentHosts.reverse_traversal
  have highEnd : high.host (Fin.last descentLetters.length) = 0 := by
    change (data.descentHosts.host (Fin.last descentLetters.length).rev).rev = _
    rw [Fin.rev_last, data.descentBegins, Fin.rev_last]
  have inCr : cr.ContainsGap layout.reverse (high.host 0) west.rev.castSucc := by
    change cr.ContainsGap layout.reverse ((data.descentHosts.host (0 : Fin (descentLetters.length + 1)).rev).rev)
      west.rev.castSucc
    simp only [Fin.rev_zero, cr, ContainsGap, reversed_gap, wallInterval, TunnelWallOrder.reverse,
      Fin.rev_castSucc, Fin.rev_rev]
    exact inside
  obtain ⟨k, within, low, loStart, loEnd, ⟨factor, sameHosts⟩, exit, atExit, side, outside⟩ :=
    maximal_opening_projection_inside_ascent ar br cr layout.reverse openingMarked
      aRays bRays cRays eKind uKind aEnd bBeg bEnd cBeg high highEnd inCr
  let skip := descentLetters.length - k
  have size : (descentLetters.drop skip).length = k := by simp only [List.length_drop, skip]; omega
  generalize tailEq : descentLetters.drop skip = underA at size
  subst k
  let suffix := descent.takeSuffix underA.length within
  have readSuffix (i : Fin underA.length) : word (suffix.junction i) = (underA.get i).junction := by
    let j : Fin descentLetters.length := ⟨skip + i.val, by have := i.isLt; dsimp [skip] at *; omega⟩
    have position : suffix.junction i = descent.junction j := Fin.ext (Nat.add_assoc _ _ _)
    rw [position, readDescent]
    simp only [j, List.get_eq_getElem, List.getElem_of_eq tailEq.symm, List.getElem_drop]
  have sameSuffix : suffix.reversed = br.takePrefix underA.length within := takeSuffix_reversed _ _ _
  have transfer {x y : JunctionInterval n underA.length} (eq : x = y)
      (proj : ar.RayProjection y layout.reverse) :
      ∃ restored : ar.RayProjection x layout.reverse, restored.host = proj.host := by
    subst y
    exact ⟨proj, rfl⟩
  obtain ⟨restored, restoredHosts⟩ := transfer sameSuffix low
  let onOpening := restored.unreverse
  let openingOnAscent := factor.unreverse
  have openStart : onOpening.host 0 = Fin.last openingLetters.length := by
    change (restored.host (0 : Fin (underA.length + 1)).rev).rev = _
    rw [restoredHosts, Fin.rev_zero, loEnd, Fin.rev_zero]
  have openEnd : onOpening.host (Fin.last underA.length) = 0 := by
    change (restored.host (Fin.last underA.length).rev).rev = _
    rw [restoredHosts, Fin.rev_last, loStart, Fin.rev_last]
  have agree : openingOnAscent.host (Fin.last openingLetters.length) =
      (data.descentHosts.takeSuffix underA.length within).host 0 := by
    change (factor.host (Fin.last openingLetters.length).rev).rev = _
    rw [Fin.rev_last]
    have h := sameHosts (Fin.last underA.length)
    rw [loEnd] at h
    rw [h]
    change (data.descentHosts.host ((Fin.last underA.length).castLE (Nat.succ_le_succ within)).rev).rev.rev =
      data.descentHosts.host _
    rw [Fin.rev_rev]
    congr 1
    apply Fin.ext
    simp only [Fin.val_rev, Fin.val_castLE, Fin.val_last, Fin.val_zero, Nat.add_zero]
    omega
  let entry := exit.rev
  have leftOfSuffix : suffix.start = entry.val + 1 := by
    have dBound := descent.fits
    have exitBound := exit.isLt
    simp only [br, reversed] at atExit
    simp only [suffix, takeSuffix, entry, Fin.val_rev]
    omega
  have rightOfSuffix : suffix.start + underA.length = west.val := by
    change descent.start + (descentLetters.length - underA.length) + underA.length = _
    omega
  have entrySide : entry.val % 2 = (opening.start + openingLetters.length) % 2 := by
    have aBound := opening.fits
    have exitBound := exit.isLt
    change exit.val % 2 ≠ (n - (opening.start + openingLetters.length)) % 2 at side
    simp only [entry, Fin.val_rev]
    omega
  have outsideEntry :
      (layout.wallRank ((word entry).switchWalls, entry.castSucc)).val <
        (wallInterval layout.wallRank (opening.gap (Fin.last openingLetters.length))).1 ∨
      (wallInterval layout.wallRank (opening.gap (Fin.last openingLetters.length))).2 <
        (layout.wallRank ((word entry).switchWalls, entry.castSucc)).val := by
    simpa only [entry, ar, reversed_gap, wallInterval, TunnelWallOrder.reverse, Fin.rev_succ,
      Fin.rev_rev, Fin.rev_zero] using outside (word entry).switchWalls
  obtain ⟨matching, cuts, labels, levels, balance⟩ := backward_projection_match_from_entry_to_west
    layout opening suffix readOpening readSuffix openingMarked westKind leftOfSuffix rightOfSuffix
    openingStart entrySide outsideEntry onOpening openStart openEnd
  have split : descentLetters = descentLetters.take skip ++ underA :=
    (List.take_append_drop skip descentLetters).symm.trans (congrArg (descentLetters.take skip ++ ·) tailEq)
  obtain ⟨under, beyond, floorRead, descentFit, openingFit, ascentFit⟩ :=
    arrangable_of_nested_valley_with_opening data ascentRays descentMarked
      (by simpa only [List.length_reverse] using openingMarked) split within onOpening openStart openEnd
      openingOnAscent agree matching cuts labels levels balance
  exact ⟨descentLetters.take skip, underA, under, beyond, split, floorRead, openingFit, descentFit, ascentFit⟩

end MapFolding.JunctionInterval
