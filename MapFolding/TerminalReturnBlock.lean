import MapFolding.TerminalTailReturn

/-! The signed ray block in a return across the terminal departure. -/

namespace MapFolding.JunctionInterval

open TunnelWallOrder RayMatching RayProjection StackAssembly

/-- When a returning path enters and leaves one host through exterior
walls, its start and finish walls are exposed to links on the entry page
whose endpoints lie in that host. -/
theorem RayProjection.return_boundary_exposed_at_last_host
    {n h m : Nat} {first : Bool} {word : Fin n → Junction}
    {outer : JunctionInterval n h} {middle : JunctionInterval n m}
    {layout : TunnelWallOrder first word}
    (route : outer.RayProjection middle layout)
    {entry exit : Fin n}
    (entryAt : middle.start = entry.val+1) (exitAt : middle.start+m = exit.val)
    (entryPage : (outer.start+h)%2 = entry.val%2)
    (exitPage : (outer.start+h)%2 = exit.val%2)
    (before : ∀ a, (layout.wallRank (a,entry.castSucc)).val <
        (wallInterval layout.wallRank (outer.gap (Fin.last h))).1 ∨
      (wallInterval layout.wallRank (outer.gap (Fin.last h))).2 <
        (layout.wallRank (a,entry.castSucc)).val)
    (after : ∀ a, (layout.wallRank (a,exit.succ)).val <
        (wallInterval layout.wallRank (outer.gap (Fin.last h))).1 ∨
      (wallInterval layout.wallRank (outer.gap (Fin.last h))).2 <
        (layout.wallRank (a,exit.succ)).val)
    (j : Fin m) (page : j.val%2=1)
      (left : route.host j.castSucc = Fin.last h)
      (right : route.host j.succ = Fin.last h) (a b : Bool) :
      let e := link (middle.letters word) j b
      ¬ BetweenWalls (layout.wallRank (middle.wall e.1)).val
        (layout.wallRank (middle.wall e.2)).val (layout.wallRank (a,middle.gap 0)).val ∧
      ¬ BetweenWalls (layout.wallRank (middle.wall e.1)).val
        (layout.wallRank (middle.wall e.2)).val
        (layout.wallRank (a,middle.gap (Fin.last m))).val := by
  let cut := middle.junction j
  let e := link (middle.letters word) j b
  have entrySide : cut.val%2 = entry.val%2 := by change (middle.start+j.val)%2 = _; omega
  have exitSide : cut.val%2 = exit.val%2 := entrySide.trans (entryPage.symm.trans exitPage)
  have afterEntry : entry < cut := by change entry.val < middle.start+j.val; omega
  have beforeExit : cut < exit := by change middle.start+j.val < _; have := j.isLt; omega
  have entryLink := layout.same_side_link_between afterEntry.ne.symm entrySide b (a ^^ (word entry).switchWalls)
  have exitLink := layout.same_side_link_between beforeExit.ne exitSide b a
  have e₁ : middle.wall e.1 = (b,cut.castSucc) := by
    simp [e,link,wall,cut,middle.gap_castSucc]
  have e₂ : middle.wall e.2 = (b ^^ (word cut).switchWalls,cut.succ) := by
    simp [e,link,wall,cut,middle.gap_succ,letters]
  have lo := route.wall_in_host e.1
  have hi := route.wall_in_host e.2
  change (layout.wallRank (false,outer.gap (route.host j.castSucc))).val <
    (layout.wallRank (middle.wall e.1)).val ∧
    (layout.wallRank (middle.wall e.1)).val < (layout.wallRank (true,outer.gap (route.host j.castSucc))).val at lo
  change (layout.wallRank (false,outer.gap (route.host j.succ))).val <
    (layout.wallRank (middle.wall e.2)).val ∧
    (layout.wallRank (middle.wall e.2)).val < (layout.wallRank (true,outer.gap (route.host j.succ))).val at hi
  rw [left,e₁] at lo
  rw [right,e₂] at hi
  have firstGap : middle.gap 0 = entry.succ := Fin.ext entryAt
  have lastGap : middle.gap (Fin.last m) = exit.castSucc := Fin.ext exitAt
  change ¬ BetweenWalls (layout.wallRank (middle.wall e.1)).val
    (layout.wallRank (middle.wall e.2)).val (layout.wallRank (a,middle.gap 0)).val ∧
    ¬ BetweenWalls (layout.wallRank (middle.wall e.1)).val
    (layout.wallRank (middle.wall e.2)).val (layout.wallRank (a,middle.gap (Fin.last m))).val
  rw [e₁,e₂,firstGap,lastGap]
  simp only [link,Bool.xor_assoc,Bool.xor_self,Bool.xor_false] at entryLink exitLink
  have outsideEntry := before (a ^^ (word entry).switchWalls)
  have outsideExit := after (a ^^ (word exit).switchWalls)
  simp only [wallInterval] at outsideEntry outsideExit
  constructor
  · apply mt entryLink.mpr
    rcases outsideEntry with low | high <;> unfold BetweenWalls <;> omega
  · apply mt exitLink.mp
    rcases outsideExit with low | high <;> unfold BetweenWalls <;> omega

/-- A same-page return with odd turn parity has nested end tunnels if
the incident entry and exit links join those ends to exterior walls. -/
theorem RayProjection.nested_return_ends_of_odd_turns
    {n h m : Nat} {first : Bool} {word : Fin n → Junction}
    {outer : JunctionInterval n h} {middle : JunctionInterval n m}
    {layout : TunnelWallOrder first word}
    (route : outer.RayProjection middle layout)
    (outerRays : ∀ j : Fin h, (word (outer.junction j)).switchWalls = true)
    {entry exit : Fin n} (entryAt : middle.start = entry.val+1) (exitAt : middle.start+m = exit.val)
    (entryPage : (outer.start+h)%2 = entry.val%2) (exitPage : (outer.start+h)%2 = exit.val%2)
    (startAt : route.host 0 = Fin.last h) (finishAt : route.host (Fin.last m) = Fin.last h)
    (oddTurns : Odd (Finset.univ.filter fun j : Fin m => !(word (middle.junction j)).switchWalls).card)
    (before : ∀ a, (layout.wallRank (a,entry.castSucc)).val <
        (wallInterval layout.wallRank (outer.gap (Fin.last h))).1 ∨
      (wallInterval layout.wallRank (outer.gap (Fin.last h))).2 <
        (layout.wallRank (a,entry.castSucc)).val)
    (after : ∀ a, (layout.wallRank (a,exit.succ)).val <
        (wallInterval layout.wallRank (outer.gap (Fin.last h))).1 ∨
      (wallInterval layout.wallRank (outer.gap (Fin.last h))).2 <
        (layout.wallRank (a,exit.succ)).val) :
    InsideTunnel (wallInterval layout.wallRank (middle.gap 0))
        (wallInterval layout.wallRank (middle.gap (Fin.last m))) ∨
      InsideTunnel (wallInterval layout.wallRank (middle.gap (Fin.last m)))
        (wallInterval layout.wallRank (middle.gap 0)) := by
  have odd : m%2 = 1 := by omega
  refine route.nested_end_tunnels_of_odd_turn_closure_at_last_host outerRays odd
    (by omega) startAt finishAt oddTurns ?_
  intro j side left right a b
  let e := link (middle.letters word) j b
  have ⟨firstFree,lastFree⟩ :=
    route.return_boundary_exposed_at_last_host entryAt exitAt entryPage exitPage before after j side left right a b
  have l : middle.wall e.1 = (b,middle.gap j.castSucc) := rfl
  have r : middle.wall e.2 = (b ^^ (word (middle.junction j)).switchWalls,middle.gap j.succ) := rfl
  have distinct (p q : Wall n) (different : p.2.val ≠ q.2.val) :
      (layout.wallRank p).val ≠ (layout.wallRank q).val :=
    fun same => different (congrArg (fun p : Wall n => p.2.val) (layout.distinct (Fin.ext same)))
  have lStart : (layout.wallRank (middle.wall e.1)).val ≠ (layout.wallRank (a,middle.gap 0)).val := by
    apply distinct
    rw [l]
    change middle.start+j.val ≠ middle.start+0
    omega
  have lEnd : (layout.wallRank (middle.wall e.1)).val ≠
      (layout.wallRank (a,middle.gap (Fin.last m))).val := by
    apply distinct
    rw [l]
    change middle.start+j.val ≠ middle.start+m
    have := j.isLt
    omega
  have rStart : (layout.wallRank (middle.wall e.2)).val ≠ (layout.wallRank (a,middle.gap 0)).val := by
    apply distinct
    rw [r]
    change middle.start+(j.val+1) ≠ middle.start+0
    omega
  have rEnd : (layout.wallRank (middle.wall e.2)).val ≠
      (layout.wallRank (a,middle.gap (Fin.last m))).val := by
    apply distinct
    rw [r]
    change middle.start+(j.val+1) ≠ middle.start+m
    omega
  have clear := (not_alternates_iff_between_walls lStart lEnd rStart rEnd).mpr
    ⟨fun h => (firstFree h).elim,fun h => (lastFree h).elim⟩
  rw [l,r] at clear
  exact fun cross => clear (Or.comm.mp cross)

/-- A projected exterior block returning to its starting host has
disjoint endpoints. Their order fixes its signed balance. -/
theorem terminal_return_block_endpoints
    {n : Nat} {first : Bool} {word : Fin n → Junction} {outerRays block : List Ray}
    (outer : JunctionInterval n outerRays.length) (middle : JunctionInterval n block.length)
    (layout : TunnelWallOrder first word)
    (outerReads : ∀ j, word (outer.junction j) = (outerRays.get j).junction)
    (middleReads : ∀ j, word (middle.junction j) = (block.get j).junction)
    {entry exit : Fin n}
    (entryAt : middle.start = entry.val+1) (exitAt : middle.start+block.length = exit.val)
    (entryPage : (outer.start+outerRays.length)%2 = entry.val%2)
    (exitPage : (outer.start+outerRays.length)%2 = exit.val%2)
    (startPhase : tunnelPhase first word (middle.gap 0) =
      tunnelPhase first word (outer.gap (Fin.last outerRays.length)))
    (route : outer.RayProjection middle layout)
    (start : route.host 0 = Fin.last outerRays.length)
    (finish : route.host (Fin.last block.length) = Fin.last outerRays.length)
    (before : ∀ a, (layout.wallRank (a,entry.castSucc)).val <
        (wallInterval layout.wallRank (outer.gap (Fin.last outerRays.length))).1 ∨
      (wallInterval layout.wallRank (outer.gap (Fin.last outerRays.length))).2 <
        (layout.wallRank (a,entry.castSucc)).val)
    (after : ∀ a, (layout.wallRank (a,exit.succ)).val <
        (wallInterval layout.wallRank (outer.gap (Fin.last outerRays.length))).1 ∨
      (wallInterval layout.wallRank (outer.gap (Fin.last outerRays.length))).2 <
        (layout.wallRank (a,exit.succ)).val) :
    let left := wallInterval layout.wallRank (middle.gap 0)
    let right := wallInterval layout.wallRank (middle.gap (Fin.last block.length))
    (BelowTunnel left right ∨ BelowTunnel right left) ∧
    balance block = if tunnelPhase first word (middle.gap 0) ^^ decide (BelowTunnel left right) then 1 else -1 := by
  have odd : block.length%2 = 1 := by omega
  have outerSwitches (j : Fin outerRays.length) : (word (outer.junction j)).switchWalls = true := by
    rw [outerReads]
    cases outerRays.get j <;> rfl
  have middleSwitches (j : Fin block.length) : (word (middle.junction j)).switchWalls = true := by
    rw [middleReads]
    cases block.get j <;> rfl
  have freeWalls := route.return_boundary_exposed_at_last_host entryAt exitAt entryPage exitPage before after
  have labelsApart := route.disjoint_end_tunnels_of_odd_closure_at_last_host
    outerSwitches middleSwitches odd (by omega) start finish (by
      intro j page atLeft atRight a b
      have ⟨freeStart,freeEnd⟩ := freeWalls j page atLeft atRight a b
      simp only [link,JunctionInterval.wall,JunctionInterval.letters,Function.comp_apply,middleSwitches,
        Bool.xor_true] at freeStart freeEnd
      unfold Alternates BetweenWalls at *
      omega)
  have startFree : route.StartWallExposedAt (Fin.last outerRays.length) :=
    fun j page left right b => (freeWalls j page left right false b).1
  have balanceEq := balance_of_backward_projection_returning_at_exit outer middle layout
    outerReads middleReads odd (by omega) startPhase route start finish startFree exitAt exitPage
    (by simpa only [wallInterval] using after)
  refine ⟨labelsApart,?_⟩
  have sign : (layout.wallRank (false,middle.gap 0)).val <
      (layout.wallRank (true,middle.gap (Fin.last block.length))).val ↔
    BelowTunnel (wallInterval layout.wallRank (middle.gap 0))
      (wallInterval layout.wallRank (middle.gap (Fin.last block.length))) := by
    have lo := layout.ordered (middle.gap 0)
    have hi := layout.ordered (middle.gap (Fin.last block.length))
    rcases labelsApart with low | high <;> simp only [BelowTunnel,wallInterval] at * <;> omega
  rw [balanceEq]
  simp only [sign]

/-- The two same-page boundary rays reverse the relative order of the
two end tunnels on the other side of the departure. -/
private theorem order_across_return_links
    {n : Nat} {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder first word) {entry exit : Fin n}
    (different : entry ≠ exit) (page : entry.val%2 = exit.val%2)
    (entryRay : (word entry).switchWalls = true) (exitRay : (word exit).switchWalls = true)
    {near far : Fin (n+1)}
    (before : InsideTunnel (wallInterval layout.wallRank entry.castSucc) (wallInterval layout.wallRank far))
    (after : InsideTunnel (wallInterval layout.wallRank exit.succ) (wallInterval layout.wallRank far))
    (starts : InsideTunnel (wallInterval layout.wallRank entry.succ) (wallInterval layout.wallRank near))
    (ends : InsideTunnel (wallInterval layout.wallRank exit.castSucc) (wallInterval layout.wallRank near))
    (apart : BelowTunnel (wallInterval layout.wallRank near) (wallInterval layout.wallRank far) ∨
      BelowTunnel (wallInterval layout.wallRank far) (wallInterval layout.wallRank near)) :
    (BelowTunnel (wallInterval layout.wallRank entry.succ) (wallInterval layout.wallRank exit.castSucc) →
      BelowTunnel (wallInterval layout.wallRank exit.succ) (wallInterval layout.wallRank entry.castSucc)) ∧
    (BelowTunnel (wallInterval layout.wallRank exit.castSucc) (wallInterval layout.wallRank entry.succ) →
      BelowTunnel (wallInterval layout.wallRank entry.castSucc) (wallInterval layout.wallRank exit.succ)) := by
  have beforeOrdered := layout.ordered entry.castSucc
  have afterOrdered := layout.ordered exit.succ
  have startOrdered := layout.ordered entry.succ
  have endOrdered := layout.ordered exit.castSucc
  have wallNe (a : Bool) :
      (layout.wallRank (a,entry.castSucc)).val ≠ (layout.wallRank (!a,exit.succ)).val := by
    intro eq
    have sides := congrArg Prod.fst (layout.distinct (Fin.ext eq))
    cases a <;> contradiction
  constructor
  · intro order
    have linked := layout.same_side_link_between different page false false
    simp only [link,entryRay,exitRay,Bool.false_xor] at linked
    have distinctWalls := wallNe false
    simp only [Bool.not_false] at distinctWalls
    rcases apart with nearLow | farLow <;> simp only [InsideTunnel,BelowTunnel,BetweenWalls,wallInterval] at * <;> omega
  · intro order
    have linked := layout.same_side_link_between different page true true
    simp only [link,entryRay,exitRay,Bool.xor_self] at linked
    have distinctWalls := wallNe true
    simp only [Bool.not_true] at distinctWalls
    rcases apart with nearLow | farLow <;> simp only [InsideTunnel,BelowTunnel,BetweenWalls,wallInterval] at * <;> omega

/-- The exterior return block can be represented at its two outer
boundaries by a single ray of the same signed balance. The statement
certifies the tunnel step, independently of the other links on the page. -/
theorem terminal_return_block_shortcut
    {n : Nat} {first : Bool} {word : Fin n → Junction} {outerRays block : List Ray}
    (outer : JunctionInterval n outerRays.length) (middle : JunctionInterval n block.length)
    (layout : TunnelWallOrder first word)
    (outerReads : ∀ j, word (outer.junction j) = (outerRays.get j).junction)
    (middleReads : ∀ j, word (middle.junction j) = (block.get j).junction)
    {border entry exit : Fin n}
    (outerEnd : outer.start+outerRays.length = border.val)
    (entryAt : middle.start = entry.val+1) (exitAt : middle.start+block.length = exit.val)
    (entryPage : border.val%2 = entry.val%2) (exitPage : border.val%2 = exit.val%2)
    (borderRay : (word border).switchWalls = true)
    (entryRay : (word entry).switchWalls = true) (exitRay : (word exit).switchWalls = true)
    (startPhase : tunnelPhase first word (middle.gap 0) =
      tunnelPhase first word (outer.gap (Fin.last outerRays.length)))
    (route : outer.RayProjection middle layout)
    (start : route.host 0 = Fin.last outerRays.length)
    (finish : route.host (Fin.last block.length) = Fin.last outerRays.length)
    (before : InsideTunnel (wallInterval layout.wallRank entry.castSucc)
      (wallInterval layout.wallRank border.succ))
    (after : InsideTunnel (wallInterval layout.wallRank exit.succ)
      (wallInterval layout.wallRank border.succ)) :
    ∃ r : Ray, balance block = r.turn ∧
      TunnelStep r.junction (tunnelPhase first word entry.castSucc)
        (wallInterval layout.wallRank entry.castSucc) (wallInterval layout.wallRank exit.succ) := by
  have port : outer.gap (Fin.last outerRays.length) = border.castSucc := Fin.ext outerEnd
  have apart := ray_tunnels_disjoint layout borderRay
  have wallOutside {g : Fin (n+1)} (inside : InsideTunnel (wallInterval layout.wallRank g)
      (wallInterval layout.wallRank border.succ)) (a : Bool) :
      (layout.wallRank (a,g)).val < (wallInterval layout.wallRank (outer.gap (Fin.last outerRays.length))).1 ∨
      (wallInterval layout.wallRank (outer.gap (Fin.last outerRays.length))).2 < (layout.wallRank (a,g)).val := by
    rw [port]
    have ordered := layout.ordered g
    rcases apart with nearLow | farLow <;> cases a <;> simp only [BelowTunnel,InsideTunnel,wallInterval] at * <;> omega
  obtain ⟨endsApart,sign⟩ := terminal_return_block_endpoints outer middle layout outerReads middleReads
    entryAt exitAt (by rwa [outerEnd]) (by rwa [outerEnd]) startPhase
    route start finish (wallOutside before) (wallOutside after)
  have firstGap : middle.gap 0 = entry.succ := Fin.ext entryAt
  have lastGap : middle.gap (Fin.last block.length) = exit.castSucc := Fin.ext exitAt
  have startInside := route.contains 0
  have endInside := route.contains (Fin.last block.length)
  simp only [ContainsGap,start,port,firstGap] at startInside
  simp only [ContainsGap,finish,port,lastGap] at endInside
  have ordered := order_across_return_links layout
    (Fin.ne_of_lt (by change entry.val < exit.val; omega)) (entryPage.symm.trans exitPage) entryRay exitRay
    before after startInside endInside apart
  rw [firstGap,lastGap] at sign endsApart
  rw [tunnelPhase_succ,entryRay,Bool.xor_true] at sign
  rcases endsApart with ascending | descending
  · have falls := ordered.1 ascending
    rw [decide_eq_true ascending] at sign
    cases phase : tunnelPhase first word entry.castSucc
    · refine ⟨.south,?_,?_⟩
      · simpa only [phase,Bool.not_false,Bool.xor_self,Bool.false_eq_true,ite_false,Ray.turn] using sign
      · exact falls
    · refine ⟨.north,?_ ,?_⟩
      · simpa only [phase,Bool.not_true,Bool.false_xor,ite_true,Ray.turn] using sign
      · exact falls
  · have rises := ordered.2 descending
    have notAscending : ¬ BelowTunnel (wallInterval layout.wallRank entry.succ)
        (wallInterval layout.wallRank exit.castSucc) := by
      have a := layout.ordered entry.succ
      have b := layout.ordered exit.castSucc
      simp only [BelowTunnel,wallInterval] at *
      omega
    rw [decide_eq_false notAscending] at sign
    cases phase : tunnelPhase first word entry.castSucc
    · refine ⟨.north,?_ ,?_⟩
      · simpa only [phase,Bool.not_false,Bool.xor_false,ite_true,Ray.turn] using sign
      · exact rises
    · refine ⟨.south,?_ ,?_⟩
      · simpa only [phase,Bool.not_true,Bool.xor_false,Bool.false_eq_true,ite_false,Ray.turn] using sign
      · exact rises

end MapFolding.JunctionInterval
