import MapFolding.ValleyProjectionSteps

/-! Project the floor of a three-turn valley into its central ascent. -/

namespace MapFolding.JunctionInterval

open TunnelForest TunnelWallOrder

variable {n leftLength floorLength ascentLength : Nat}
variable {first : Bool} {word : Fin n → Junction}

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
        ∃ route : ascent.reversed.RayProjection (floor.reversed.takePrefix k within) layout.reverse,
          route.host 0 = Fin.last ascentLength ∧ route.host (Fin.last k) = 0 ∧
          (floor.start+(floorLength-k))%2 = (finalEast.val+1)%2 ∧
          InsideTunnel
            (wallInterval layout.wallRank (floor.gap ⟨floorLength-k,by omega⟩))
            (wallInterval layout.wallRank finalEast.succ) := by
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
    refine Or.inr ⟨floorLength,le_rfl,route,starts,reached,by omega,?_⟩
    have index : (⟨floorLength-floorLength,by omega⟩ : Fin (floorLength+1)) = 0 :=
      Fin.ext (Nat.sub_self _)
    rw [index,floorFirst]
    exact together aContains bInC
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
    refine Or.inr ⟨k,within,route,starts,atFar,?_,firstP.symm ▸ enters⟩
    have value := congrArg Fin.val firstP
    change floor.start+(floorLength-k) = j.val+1 at value
    omega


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
  have eastTurn : (word east).switchWalls = false := by rw [eastKind]; rfl
  have aFirst : outer.gap 0 = east.succ := Fin.ext (by simpa [gap] using aStart)
  have cLast : ascent.gap (Fin.last cLength) = east.castSucc := Fin.ext cEnd
  have cFirst : ascent.gap 0 = west.succ := Fin.ext (by change ascent.start+0 = west.val+1; simpa using cStart)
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
      let j : Fin bLength := ⟨k,within⟩
      let cut := middle.junction j
      let host := route.host (Fin.last k)
      by_cases far : host = Fin.last aLength
      · exact ⟨k,Nat.le_succ _,route,start,Or.inl far⟩
      have held : outer.ContainsGap layout host cut.castSucc := route.contains (Fin.last k)
      have next : ∃ q, (q = host ∨ outer.AdjacentOnSide (cut.val%2) host q) ∧
          outer.ContainsGap layout q cut.succ := by
        by_cases init : host = 0
        · by_cases sameSide : east.val % 2 = cut.val % 2
          · have different : east ≠ cut := by
              intro eq
              have val := congrArg Fin.val eq
              change east.val = middle.start+j.val at val
              have := j.isLt
              omega
            have lowerHost := agree j.isLt.le route start (Fin.last k)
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

end MapFolding.JunctionInterval
