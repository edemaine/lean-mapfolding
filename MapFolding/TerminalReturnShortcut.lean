import MapFolding.TerminalReturnBlock
import MapFolding.TunnelBlockContraction

/-! Identify which retained links can obstruct a shortcut across a return block. -/

namespace MapFolding.TunnelWallOrder

open StackAssembly JunctionInterval RayMatching

private theorem wall_le_outside_tunnel
    {n : Nat} {first : Bool} {word : Fin n → Junction} (layout : TunnelWallOrder first word)
    {column roof : Fin (n+1)} (outside : ¬ InsideTunnel (wallInterval layout.wallRank column)
        (wallInterval layout.wallRank roof)) (a : Bool) :
    (layout.wallRank (a,column)).val ≤ (wallInterval layout.wallRank roof).1 ∨
      (wallInterval layout.wallRank roof).2 ≤ (layout.wallRank (a,column)).val := by
  by_cases same : column = roof
  · subst column
    cases a
    · exact Or.inl le_rfl
    · exact Or.inr le_rfl
  · have apart := layout.laminar same
    have above := layout.wall_outside_of_disjoint_or_enclosing
      (apart.imp id (Or.imp id (fun h => h.resolve_left outside))) a
    exact above.imp (·.le) (·.le)

private theorem link_constant_inside_tunnel
    {n : Nat} {first : Bool} {word : Fin n → Junction} (layout : TunnelWallOrder first word)
    {kept : Fin n} {roof p q : Fin (n+1)}
    (left : ¬ InsideTunnel (wallInterval layout.wallRank kept.castSucc) (wallInterval layout.wallRank roof))
    (right : ¬ InsideTunnel (wallInterval layout.wallRank kept.succ) (wallInterval layout.wallRank roof))
    (pIn : InsideTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank roof))
    (qIn : InsideTunnel (wallInterval layout.wallRank q) (wallInterval layout.wallRank roof))
    (a b c : Bool) :
    let e := link word kept c
    BetweenWalls (layout.wallRank e.1).val (layout.wallRank e.2).val (layout.wallRank (a,p)).val ↔
      BetweenWalls (layout.wallRank e.1).val (layout.wallRank e.2).val (layout.wallRank (b,q)).val := by
  have low := wall_le_outside_tunnel layout left c
  have high := wall_le_outside_tunnel layout right (c ^^ (word kept).switchWalls)
  have pOrdered := layout.ordered p
  have qOrdered := layout.ordered q
  cases a <;> cases b <;> rcases low with lo | lo <;> rcases high with hi | hi <;>
    simp only [BetweenWalls,link,InsideTunnel,wallInterval] at * <;> omega

/-- A crossing of the return shortcut requires a retained ray connecting
the two tunnels of the departure. A cut outside either tunnel cannot
separate the shortcut endpoints on their folded page. -/
theorem crossing_return_shortcut_requires_bridge
    {n : Nat} {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder first word) {border entry exit kept : Fin n}
    (keptEntry : kept ≠ entry) (keptExit : kept ≠ exit)
    (entryPage : kept.val%2 = entry.val%2) (exitPage : kept.val%2 = exit.val%2)
    (borderRay : (word border).switchWalls = true)
    (entryRay : (word entry).switchWalls = true) (exitRay : (word exit).switchWalls = true)
    (before : InsideTunnel (wallInterval layout.wallRank entry.castSucc)
      (wallInterval layout.wallRank border.succ))
    (starts : InsideTunnel (wallInterval layout.wallRank entry.succ)
      (wallInterval layout.wallRank border.castSucc))
    (ends : InsideTunnel (wallInterval layout.wallRank exit.castSucc)
      (wallInterval layout.wallRank border.castSucc))
    (after : InsideTunnel (wallInterval layout.wallRank exit.succ)
      (wallInterval layout.wallRank border.succ))
    {a b c : Bool}
    (crosses : let e := link word kept a
      Alternates (layout.wallRank e.1).val (layout.wallRank e.2).val
        (layout.wallRank (b,entry.castSucc)).val (layout.wallRank (c,exit.succ)).val) :
    (word kept).switchWalls = true ∧
      ((InsideTunnel (wallInterval layout.wallRank kept.castSucc) (wallInterval layout.wallRank border.castSucc) ∧
        InsideTunnel (wallInterval layout.wallRank kept.succ) (wallInterval layout.wallRank border.succ)) ∨
      (InsideTunnel (wallInterval layout.wallRank kept.castSucc) (wallInterval layout.wallRank border.succ) ∧
        InsideTunnel (wallInterval layout.wallRank kept.succ) (wallInterval layout.wallRank border.castSucc))) := by
  let e := link word kept a
  let t := wallInterval layout.wallRank
  let near := border.castSucc
  let far := border.succ
  let inNear (p : Fin (n+1)) := InsideTunnel (t p) (t near)
  let inFar (p : Fin (n+1)) := InsideTunnel (t p) (t far)
  have disjoint := ray_tunnels_disjoint layout borderRay
  have noBoth {p : Fin (n+1)} (x : inNear p) (y : inFar p) : False := by
    have width := layout.ordered p
    change InsideTunnel (t p) (t near) at x
    change InsideTunnel (t p) (t far) at y
    rcases disjoint with lo | hi <;> simp only [t,near,far,InsideTunnel,BelowTunnel,wallInterval] at * <;> omega
  have different {v q : Wall n} (ne : v.2.val ≠ q.2.val) : (layout.wallRank v).val ≠ (layout.wallRank q).val :=
    fun eq => ne (congrArg (fun p : Wall n => p.2.val) (layout.distinct (Fin.ext eq)))
  have neAtEntry (p : Bool) : kept.val+p.toNat ≠ entry.val := by
    have ne := Fin.val_injective.ne keptEntry
    cases p <;> simp only [Bool.toNat_false,Bool.toNat_true,Nat.add_zero] <;> omega
  have neAtExit (p : Bool) : kept.val+p.toNat ≠ exit.val+1 := by
    have ne := Fin.val_injective.ne keptExit
    cases p <;> simp only [Bool.toNat_false,Bool.toNat_true,Nat.add_zero] <;> omega
  have noncross := not_alternates_iff_between_walls
    (different (neAtEntry false)) (different (neAtExit false))
    (different (neAtEntry true)) (different (neAtExit true))
    (a := (layout.wallRank e.1).val) (b := (layout.wallRank e.2).val)
    (x := (layout.wallRank (b,entry.castSucc)).val) (y := (layout.wallRank (c,exit.succ)).val)
  have bridgeToA := layout.same_side_link_between keptEntry entryPage a b
  have bridgeToB := layout.same_side_link_between keptExit exitPage a (!c)
  simp only [link,entryRay,exitRay,Bool.xor_true,Bool.not_not] at bridgeToA bridgeToB
  have someNear : inNear kept.castSucc ∨ inNear kept.succ := by
    by_contra! out
    have same := link_constant_inside_tunnel layout out.1 out.2 starts ends (!b) (!c) a
    exact (noncross.mpr (bridgeToA.trans (same.trans bridgeToB))) crosses
  have someFar : inFar kept.castSucc ∨ inFar kept.succ := by
    by_contra! out
    exact (noncross.mpr (link_constant_inside_tunnel layout out.1 out.2 before after b c a)) crosses
  have connects : (inNear kept.castSucc ∧ inFar kept.succ) ∨
      (inFar kept.castSucc ∧ inNear kept.succ) := by
    rcases someNear with nearLeft | nearRight <;> rcases someFar with farLeft | farRight
    · exact (noBoth nearLeft farLeft).elim
    · exact Or.inl ⟨nearLeft,farRight⟩
    · exact Or.inr ⟨farLeft,nearRight⟩
    · exact (noBoth nearRight farRight).elim
  refine ⟨?_,connects⟩
  have step := layout.step kept
  have aWidth := layout.ordered kept.castSucc
  have bWidth := layout.ordered kept.succ
  cases h : word kept <;> simp only [h,Junction.switchWalls,TunnelStep] at step ⊢
  all_goals
    simp only [inNear,inFar,t,near,far,InsideTunnel,BelowTunnel,wallInterval] at *
    rcases connects with ⟨l,r⟩ | ⟨l,r⟩ <;> rcases disjoint with lo | hi <;> omega

/-- A link crossing a shortcut between strictly nested
tunnels has an endpoint tunnel strictly inside the larger one. -/
theorem crossing_shortcut_requires_endpoint_inside
    {n : Nat} {first : Bool} {word : Fin n → Junction}
    (layout : TunnelWallOrder first word) {kept : Fin n} {inner outer : Fin (n+1)}
    (left : kept.castSucc ≠ outer) (right : kept.succ ≠ outer)
    (nested : InsideTunnel (wallInterval layout.wallRank inner) (wallInterval layout.wallRank outer))
    {a b : Bool}
    (crossing : let e := link word kept a
      Alternates (layout.wallRank e.1).val (layout.wallRank e.2).val
        (layout.wallRank (b,inner)).val (layout.wallRank (b,outer)).val) :
    InsideTunnel (wallInterval layout.wallRank kept.castSucc) (wallInterval layout.wallRank outer) ∨
      InsideTunnel (wallInterval layout.wallRank kept.succ) (wallInterval layout.wallRank outer) := by
  by_contra! outside
  have leftOutside := layout.wall_outside_of_disjoint_or_enclosing
    ((layout.laminar left).imp id (Or.imp id fun h => h.resolve_left outside.1)) a
  have rightOutside := layout.wall_outside_of_disjoint_or_enclosing
    ((layout.laminar right).imp id (Or.imp id fun h => h.resolve_left outside.2))
      (a ^^ (word kept).switchWalls)
  let x := (layout.wallRank (a,kept.castSucc)).val
  let y := (layout.wallRank (a ^^ (word kept).switchWalls,kept.succ)).val
  let lo := (layout.wallRank (false,outer)).val
  let hi := (layout.wallRank (true,outer)).val
  let i := (layout.wallRank (b,inner)).val
  have inside : lo < i ∧ i < hi := by
    have ordered := layout.ordered inner
    cases b <;> simp only [i,lo,hi,InsideTunnel,wallInterval] at nested ⊢ <;> omega
  change x < lo ∨ hi < x at leftOutside
  change y < lo ∨ hi < y at rightOutside
  have ordered := layout.ordered outer
  change lo < hi at ordered
  have clear {j : Nat} (atWall : j = lo ∨ j = hi) : ¬ Alternates x y i j := by
    rcases inside with ⟨loI,iHi⟩
    rcases atWall with rfl | rfl
    · have side : lo ≤ i := loI.le
      by_cases h : x ≤ y
      · simp only [Alternates,min_eq_left h,max_eq_right h,min_eq_right side,max_eq_left side]
        rcases leftOutside with lx | lx <;> rcases rightOutside with ly | ly <;> omega
      · have order : y ≤ x := Nat.le_of_not_ge h
        simp only [Alternates,min_eq_right order,max_eq_left order,min_eq_right side,max_eq_left side]
        rcases leftOutside with lx | lx <;> rcases rightOutside with ly | ly <;> omega
    · have side : i ≤ hi := iHi.le
      by_cases h : x ≤ y
      · simp only [Alternates,min_eq_left h,max_eq_right h,min_eq_left side,max_eq_right side]
        rcases leftOutside with lx | lx <;> rcases rightOutside with ly | ly <;> omega
      · have order : y ≤ x := Nat.le_of_not_ge h
        simp only [Alternates,min_eq_right order,max_eq_left order,min_eq_left side,max_eq_right side]
        rcases leftOutside with lx | lx <;> rcases rightOutside with ly | ly <;> omega
  exact clear (j := (layout.wallRank (b,outer)).val)
    (by cases b; exacts [Or.inl rfl,Or.inr rfl]) crossing

/-- A return block can be contracted by checking the retained same-page
rays that bridge the two departure tunnels. The shortened wall order
uses the original coordinates of the retained columns. -/
theorem exists_wall_order_of_terminal_return_shortcut
    {n d : Nat} {first : Bool} {word : Fin (n+d) → Junction}
    (layout : TunnelWallOrder first word) (seam : Fin n)
    {outerRays block : List Ray}
    (outer : JunctionInterval (n+d) outerRays.length) (middle : JunctionInterval (n+d) block.length)
    (outerReads : ∀ j, word (outer.junction j) = (outerRays.get j).junction)
    (middleReads : ∀ j, word (middle.junction j) = (block.get j).junction)
    {border entry exit : Fin (n+d)}
    (entryIndex : entry.val = seam.val) (exitIndex : exit = eraseBlockCut seam seam d)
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
      (wallInterval layout.wallRank border.succ))
    (clearBridge : ∀ j, j ≠ seam → j.val%2 = seam.val%2 →
      let kept := eraseBlockCut seam j d
      ((InsideTunnel (wallInterval layout.wallRank kept.castSucc) (wallInterval layout.wallRank border.castSucc) ∧
          InsideTunnel (wallInterval layout.wallRank kept.succ) (wallInterval layout.wallRank border.succ)) ∨
        (InsideTunnel (wallInterval layout.wallRank kept.castSucc) (wallInterval layout.wallRank border.succ) ∧
          InsideTunnel (wallInterval layout.wallRank kept.succ) (wallInterval layout.wallRank border.castSucc))) →
      ∀ a b, let e := link word kept a
        ¬ Alternates (layout.wallRank e.1).val (layout.wallRank e.2).val
          (layout.wallRank (b,entry.castSucc)).val (layout.wallRank (!b,exit.succ)).val) :
    ∃ r : Ray, balance block = r.turn ∧
      ∃ shortened : TunnelWallOrder first (fun j => if j = seam then r.junction else eraseBlockWord seam word j),
        ∀ a b, shortened.wallRank a < shortened.wallRank b ↔
          layout.eraseBlockCoord seam a < layout.eraseBlockCoord seam b := by
  obtain ⟨r,weight,step⟩ := terminal_return_block_shortcut outer middle layout outerReads middleReads
    outerEnd entryAt exitAt entryPage exitPage borderRay entryRay exitRay startPhase route start finish before after
  have extent : exit.val = seam.val+d := by
    simp [exitIndex,eraseBlockCut]
  have excess : d = block.length+1 := by omega
  have odd : block.length%2 = 1 := by omega
  have even : Even d := Nat.even_iff.mpr (by omega)
  have entryCol : eraseBlockColumn seam d seam.castSucc = entry.castSucc := Fin.ext (by simp [eraseBlockColumn,entryIndex])
  have exitCol : eraseBlockColumn seam d seam.succ = exit.succ := Fin.ext (by
    change (if seam.val+1 ≤ seam.val then seam.val+1 else seam.val+1+d) = exit.val+1
    simp only [Nat.not_succ_le_self,ite_false]
    omega)
  have rays (j : Fin block.length) : (word (middle.junction j)).switchWalls = true := by
    rw [middleReads]
    cases block.get j <;> rfl
  have phaseAtExit : tunnelPhase first word entry.castSucc = tunnelPhase first word exit.castSucc := by
    have firstGap : middle.gap 0 = entry.succ := Fin.ext entryAt
    have lastGap : middle.gap (Fin.last block.length) = exit.castSucc := Fin.ext exitAt
    rw [← lastGap,RayProjection.phase_along_ray_run middle rays,firstGap,tunnelPhase_succ,entryRay]
    simp only [Fin.val_last,odd,decide_true,Bool.xor_true,Bool.not_not]
  have phase : tunnelPhase first word (eraseBlockColumn seam d seam.castSucc) =
      tunnelPhase first word (eraseBlockCut seam seam d).castSucc := by
    rw [entryCol,← exitIndex]
    exact phaseAtExit
  refine ⟨r,weight,exists_wall_order_of_ray_shortcut layout seam even phase (exitIndex ▸ exitRay)
    r.junction (by cases r <;> rfl) ?_ ?_⟩
  · simpa only [entryCol,exitCol] using step
  · intro j ne same a b
    dsimp only
    intro cross
    let kept := eraseBlockCut seam j d
    have notEntry : kept ≠ entry := by
      intro eq
      have vals := congrArg Fin.val eq
      have diff := Fin.val_injective.ne ne
      change (if j.val < seam.val then j.val else j.val+d) = entry.val at vals
      split_ifs at vals <;> omega
    have notExit : kept ≠ exit := by
      intro eq
      have vals := congrArg Fin.val eq
      have diff := Fin.val_injective.ne ne
      change (if j.val < seam.val then j.val else j.val+d) = exit.val at vals
      split_ifs at vals <;> omega
    have page : kept.val%2 = entry.val%2 := by
      have parity := Nat.even_iff.mp even
      change (if j.val < seam.val then j.val else j.val+d)%2 = entry.val%2
      split_ifs <;> omega
    rw [entryCol,exitCol] at cross
    exact clearBridge j ne same ((crossing_return_shortcut_requires_bridge layout
      notEntry notExit page
      (page.trans (entryPage.symm.trans exitPage)) borderRay entryRay exitRay before
      (by simpa only [ContainsGap,start,show outer.gap (Fin.last outerRays.length) = border.castSucc from Fin.ext outerEnd,
        show middle.gap 0 = entry.succ from Fin.ext entryAt] using route.contains 0)
      (by simpa only [ContainsGap,finish,show outer.gap (Fin.last outerRays.length) = border.castSucc from Fin.ext outerEnd,
        show middle.gap (Fin.last block.length) = exit.castSucc from Fin.ext exitAt]
        using route.contains (Fin.last block.length)) after cross).2) a b cross

end MapFolding.TunnelWallOrder
