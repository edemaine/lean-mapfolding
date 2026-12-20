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
                (layout.wallRank ((word entry).switchWalls,entry.castSucc)).val) := by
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
  rcases valley_reaches_far_end left floor ascent layout leftRays floorRays ascentRays eastKind westKind
    leftEnd floorStart floorEnd ascentStart with found | rightRoute
  · exact Or.inl found
  obtain ⟨k,within,route,starts,ends⟩ := exists_maximal_projection_from_east ascent.reversed
    floor.reversed layout.reverse marked cRays bRays revEast ascentRevEnd floorRevStart
  rcases ends with full | ⟨exit,when,atFar,page,outside⟩
  · subst k
    change ascent.reversed.RayProjection floor.reversed layout.reverse at route
    let restored := route.unreverse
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
      have atWest : restored.host (Fin.last floorLength) = 0 := by
        change (route.host (Fin.last floorLength).rev).rev = 0
        rw [Fin.rev_last,starts,Fin.rev_last]
      have westGap : ascent.gap 0 = west.succ := Fin.ext (by
        change ascent.start+0 = west.val+1
        simpa only [Nat.add_zero] using ascentStart)
      exact other.cannot_finish_inside_west_outer leftRays floorRays leftEnd floorStart floorEnd eastKind westKind
        otherStart far (by simpa only [ContainsGap,atWest,westGap] using track))
    have eastGap : left.gap (Fin.last leftLength) = east.castSucc := Fin.ext leftEnd
    have revNested : InsideTunnel
        (wallInterval layout.reverse.wallRank (ascent.reversed.gap (route.host (Fin.last floorLength))))
        (wallInterval layout.reverse.wallRank east.rev.succ) := by
      have restoredStart : restored.host 0 = (route.host (Fin.last floorLength)).rev := by
        change (route.host (0 : Fin (floorLength+1)).rev).rev = _
        rw [Fin.rev_zero]
      simpa only [wallInterval,TunnelWallOrder.reverse,reversed_gap,Fin.rev_rev,Fin.rev_succ,otherStart,eastGap,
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
      simpa only [restoredLast,otherStart,finalOuter,eastGap] using ascentInside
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
    have atWest : restored.host (Fin.last floorLength) = 0 := by
      change (route.host (Fin.last floorLength).rev).rev = 0
      rw [Fin.rev_last,starts,Fin.rev_last]
    have outerWall : (layout.wallRank ((word east).switchWalls,east.castSucc)).val <
        (wallInterval layout.wallRank finalEast.castSucc).1 := by
      rw [eastTurn]
      exact aContains.1
    refine Or.inr ⟨floorLength,le_rfl,?_⟩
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
    refine Or.inr ⟨k,within,restored,startsAtEnd,endsAtStart,j,value,side.symm,enters,?_⟩
    exact external_wall_of_ray_entry layout j ray (firstP ▸ inC) outC _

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
  have sameLength : floorLetters.length%2 = ascentLetters.length%2 := by omega
  have startSide : floor.start%2 = (ascent.start+ascentLetters.length+1)%2 := by omega
  have floorLast : floor.gap (Fin.last floorLetters.length) = west.castSucc := Fin.ext fEnd
  have ascentFirst : ascent.gap 0 = west.succ := Fin.ext (by simpa [gap] using cStart)
  have ascentLast : ascent.gap (Fin.last ascentLetters.length) = east.castSucc := Fin.ext cEnd
  have rise : (word west).switchWalls = false := by rw [westKind]; rfl
  have phase : tunnelPhase first word (floor.gap 0) =
      tunnelPhase first word (ascent.gap (Fin.last ascentLetters.length)) := by
    rw [RayProjection.phase_along_ray_run ascent ascentRays (Fin.last ascentLetters.length),
      ascentFirst,tunnelPhase_succ,rise,Bool.xor_false,← floorLast,
      RayProjection.phase_along_ray_run floor floorRays (Fin.last floorLetters.length)]
    simp only [Fin.val_last,sameLength,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  have startFree : floorHosts.StartWallExposedAt (Fin.last ascentLetters.length) := by
    intro j odd atLeft atRight b
    have hosted (p : Fin (floorLetters.length+1)) (atLast : floorHosts.host p = Fin.last ascentLetters.length) :
        InsideTunnel (wallInterval layout.wallRank (floor.gap p)) (wallInterval layout.wallRank east.castSucc) := by
      simpa only [ContainsGap,atLast,ascentLast] using floorHosts.contains p
    exact start_wall_clear_of_external_entry floor layout fStart east.castSucc j odd
      (hosted j.castSucc atLeft) (hosted j.succ atRight) outside b
  obtain ⟨cMatch,cCuts,cLabels,cLevels⟩ := RayProjection.backward_projection_match ascent floor layout
    readAscent readFloor startSide phase floorHosts starts finishes startFree
  have total := RayProjection.balance_of_backward_projection ascent floor layout readAscent readFloor
    ascentMarked startSide phase sameLength floorHosts starts finishes startFree
    (floorHosts.flattened_finish_free_at_west westKind fEnd cStart finishes)
  rw [← RayMatching.balance_reverse ascentLetters] at total
  apply RayMatching.arrangable_of_compressed_prefix dMatch cMatch dLabels cLabels dLevels cLevels descentMarked total
  intro i early
  let cut := floorHosts.firstCrossing starts finishes (i.cast List.length_reverse).rev
  have fits : cut.cut.val < k := by
    rw [cCuts i,dCuts] at early
    exact early.trans_lt ((throughDescent.forwardCrossing atStart atEnd _).cut.isLt)
  obtain ⟨j,atCut⟩ := first_crossing_of_composed_projection descentHosts floorHosts within throughDescent
    atStart atEnd ascentRays (descentBegins.trans starts.symm) cut fits
  exact ⟨j,(dCuts j).trans (atCut.trans (cCuts i).symm)⟩

end MapFolding.JunctionInterval
