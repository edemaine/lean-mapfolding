import MapFolding.TerminalProjectionComposition
import MapFolding.TerminalDeparture

/-! Follow the floor through the terminal prefix to the two exterior tunnels. -/

namespace MapFolding.JunctionInterval

open TunnelWallOrder RayProjection

/-- If the terminal run leaves the ascent tunnel after reaching its first
host, the reversed floor reaches that departure without leaving the terminal
prefix. -/
theorem floor_projects_into_departing_terminal
    {n a b c : Nat} {first : Bool} {word : Fin n → Junction}
    {outer : JunctionInterval n a} {terminal : JunctionInterval n b}
    {floor : JunctionInterval n c} {layout : TunnelWallOrder first word}
    (onTerminal : outer.RayProjection terminal layout) (onFloor : outer.RayProjection floor layout)
    (hostMarked : 0 < a) (terminalMarked : 0 < b)
    (hostRays : ∀ j, (word (outer.junction j)).switchWalls = true)
    (terminalRays : ∀ j, (word (terminal.junction j)).switchWalls = true)
    (floorRays : ∀ j, (word (floor.junction j)).switchWalls = true)
    (terminalStart : onTerminal.host 0 = Fin.last a)
    (floorStart : onFloor.host 0 = 0) (floorEnd : onFloor.host (Fin.last c) = Fin.last a)
    {east entry departure : Fin n} (eastKind : word east = .east)
    (hostEndAt : outer.start+a = east.val) (afterEast : terminal.start = east.val+1)
    (beforeEast : floor.start+c < east.val) (entryAt : floor.start = entry.val+1)
    (departureAt : terminal.start+b = departure.val) (departs : (word departure).switchWalls = true)
    (nearTurn : terminal.ContainsGap layout 0 (floor.gap (Fin.last c)))
    {roof : Fin (n+1)}
    (floorInside : ∀ p, InsideTunnel (wallInterval layout.wallRank (floor.gap p))
      (wallInterval layout.wallRank roof))
    (terminalInside : ∀ p, InsideTunnel (wallInterval layout.wallRank (terminal.gap p))
      (wallInterval layout.wallRank roof))
    (entryOutside : ¬ InsideTunnel (wallInterval layout.wallRank entry.castSucc)
      (wallInterval layout.wallRank roof))
    (departsOutside : ¬ InsideTunnel (wallInterval layout.wallRank departure.succ)
      (wallInterval layout.wallRank roof)) :
    ∃ low : terminal.reversed.RayProjection floor.reversed layout.reverse,
      low.host 0 = Fin.last b ∧ low.host (Fin.last c) = 0 := by
  let h := outer.reversed
  let t := terminal.reversed
  let f := floor.reversed
  let upper := onTerminal.reverse_traversal
  let middle := onFloor.reverse_traversal
  have upperFinish : upper.host (Fin.last b) = 0 := by
    change (onTerminal.host (Fin.last b).rev).rev = 0
    simp only [Fin.rev_last,terminalStart]
  have middleStart : middle.host 0 = 0 := by
    change (onFloor.host (0 : Fin (c+1)).rev).rev = 0
    simp only [Fin.rev_zero,floorEnd,Fin.rev_last]
  have middleFinish : middle.host (Fin.last c) = Fin.last a := by
    change (onFloor.host (Fin.last c).rev).rev = Fin.last a
    simp only [Fin.rev_last,floorStart,Fin.rev_zero]
  have reverseRays {m : Nat} (run : JunctionInterval n m)
      (rays : ∀ j, (word (run.junction j)).switchWalls = true) (j : Fin m) :
      ((word (run.reversed.junction j).rev).reverseTurn).switchWalls = true := by
    simp only [reversed_junction,Fin.rev_rev,Junction.switchWalls_reverseTurn,rays]
  have west : (word east.rev.rev).reverseTurn = .west := by rw [Fin.rev_rev,eastKind]; rfl
  have hostFits := outer.fits
  have floorFits := floor.fits
  have terminalFits := terminal.fits
  have westAt : t.start+b = east.rev.val := by
    simp only [t,reversed,Fin.val_rev]
    have := east.isLt
    omega
  have fAfter : east.rev.val < f.start := by
    simp only [f,reversed,Fin.val_rev]
    omega
  have firstPage : (h.junction ⟨0,hostMarked⟩).val%2 ≠ east.rev.val%2 := by
    change (n-(outer.start+a)+0)%2 ≠ _
    simp only [Fin.val_rev]
    have := east.isLt
    omega
  have firstHost : h.gap 0 = east.rev.succ := by
    apply Fin.rev_injective
    simpa only [h,reversed_gap,Fin.rev_zero,Fin.rev_rev,Fin.rev_succ]
      using (show outer.gap (Fin.last a) = east.castSucc from Fin.ext hostEndAt)
  have starts : t.ContainsGap layout.reverse (Fin.last b) (f.gap 0) := by
    simpa only [t,f,ContainsGap,wallInterval,TunnelWallOrder.reverse,reversed_gap,
      Fin.rev_rev,Fin.rev_zero,Fin.rev_last] using nearTurn
  have under (p : Fin (b+1)) : InsideTunnel (wallInterval layout.reverse.wallRank (t.gap p))
      (wallInterval layout.reverse.wallRank roof.rev) := by
    simpa only [t,wallInterval,TunnelWallOrder.reverse,reversed_gap,Fin.rev_rev] using terminalInside p.rev
  have outside : ¬ InsideTunnel (wallInterval layout.reverse.wallRank entry.rev.succ)
      (wallInterval layout.reverse.wallRank roof.rev) := by
    simpa only [wallInterval,TunnelWallOrder.reverse,Fin.rev_succ,Fin.rev_rev] using entryOutside
  have edgeAt : f.start+c = entry.rev.val := by
    simp only [f,reversed,Fin.val_rev]
    have := entry.isLt
    omega
  obtain ⟨k,fits,route,start,finish,full | ⟨cut,cutAt,offPage,leaves⟩⟩ :=
    exists_nested_backward_projection_with_stop upper middle hostMarked terminalMarked
      (reverseRays outer hostRays) (reverseRays terminal terminalRays) (reverseRays floor floorRays)
      upperFinish middleStart middleFinish west westAt fAfter firstPage firstHost starts under outside edgeAt
  · subst k
    exact ⟨route,start,finish⟩
  · let next := floor.junction cut.rev
    have jBefore : next.val < departure.val := by
      have bound := cut.rev.isLt
      change floor.start+cut.rev.val < departure.val
      omega
    have page : departure.val%2 = next.val%2 := by
      rw [reversed_junction] at offPage
      change (next.rev.val)%2 ≠ (n-(terminal.start+b)+0)%2 at offPage
      simp only [Fin.val_rev] at offPage
      have := departure.isLt
      omega
    have pre : InsideTunnel (wallInterval layout.wallRank next.succ)
        (wallInterval layout.wallRank departure.castSucc) := by
      have curr := route.contains (Fin.last k)
      have atCut : (f.takePrefix k fits).gap (Fin.last k) = (f.junction cut).castSucc :=
        Fin.ext (by change f.start+k = f.start+cut.val; rw [cutAt])
      have atExit : terminal.gap (Fin.last b) = departure.castSucc := Fin.ext departureAt
      change t.ContainsGap layout.reverse (route.host (Fin.last k)) ((f.takePrefix k fits).gap (Fin.last k)) at curr
      rw [finish,atCut,ContainsGap] at curr
      simpa only [t,f,wallInterval,TunnelWallOrder.reverse,reversed_gap,reversed_junction,
        Fin.rev_castSucc,Fin.rev_succ,Fin.rev_rev,Fin.rev_zero,atExit,next] using curr
    have underFloor : InsideTunnel (wallInterval layout.wallRank next.castSucc) (wallInterval layout.wallRank roof) := by
      simpa only [next,floor.gap_castSucc] using floorInside cut.rev.castSucc
    have different : departure ≠ next := fun h => (Nat.ne_of_lt jBefore) (congrArg Fin.val h.symm)
    have step := ray_interiors_iff_of_noncrossing different page departs layout.ordered layout.laminar
      (layout.step departure) (layout.links _ _ different page)
    rcases step.mpr (Or.inl pre) with still | crossed
    · apply (leaves ?_).elim
      have atExit : terminal.gap (Fin.last b) = departure.castSucc := Fin.ext departureAt
      simpa only [ContainsGap,t,f,wallInterval,TunnelWallOrder.reverse,reversed_gap,reversed_junction,
        Fin.rev_succ,Fin.rev_rev,Fin.rev_zero,atExit,next] using still
    · have atExit : terminal.gap (Fin.last b) = departure.castSucc := Fin.ext departureAt
      have prior := terminalInside (Fin.last b)
      rw [atExit] at prior
      have away := disjoint_of_leaving_host layout prior departsOutside (ray_tunnels_disjoint layout departs)
      have width := layout.ordered next.castSucc
      simp only [BelowTunnel,InsideTunnel,wallInterval] at away underFloor crossed ⊢
      rcases away with below | above <;> omega

/-- The floor entry tunnels are nested inside the respective terminal
departure tunnels. -/
theorem floor_entry_tunnels_under_terminal_departure
    {n b c : Nat} {first : Bool} {word : Fin n → Junction}
    {terminal : JunctionInterval n b} {floor : JunctionInterval n c}
    {layout : TunnelWallOrder first word}
    (low : terminal.reversed.RayProjection floor.reversed layout.reverse)
    (finish : low.host (Fin.last c) = 0)
    {entry departure : Fin n} (entryAt : floor.start = entry.val+1)
    (departureAt : terminal.start+b = departure.val) (departs : (word departure).switchWalls = true)
    (different : departure ≠ entry) (page : departure.val%2 = entry.val%2)
    {roof : Fin (n+1)}
    (terminalInside : InsideTunnel (wallInterval layout.wallRank departure.castSucc)
      (wallInterval layout.wallRank roof))
    (entryOutside : ¬ InsideTunnel (wallInterval layout.wallRank entry.castSucc)
      (wallInterval layout.wallRank roof)) :
    InsideTunnel (wallInterval layout.wallRank entry.succ) (wallInterval layout.wallRank departure.castSucc) ∧
      InsideTunnel (wallInterval layout.wallRank entry.castSucc) (wallInterval layout.wallRank departure.succ) := by
  have atEntry : floor.gap 0 = entry.succ := Fin.ext entryAt
  have atExit : terminal.gap (Fin.last b) = departure.castSucc := Fin.ext departureAt
  have held : InsideTunnel (wallInterval layout.wallRank entry.succ)
      (wallInterval layout.wallRank departure.castSucc) := by
    have atFinish := low.contains (Fin.last c)
    simpa only [ContainsGap,finish,wallInterval,TunnelWallOrder.reverse,reversed_gap,Fin.rev_last,
      Fin.rev_rev,Fin.rev_zero,atEntry,atExit] using atFinish
  have step := ray_interiors_iff_of_noncrossing different page departs layout.ordered layout.laminar
    (layout.step departure) (layout.links _ _ different page)
  exact ⟨held, (step.mpr (Or.inl held)).resolve_left fun stays =>
    entryOutside ⟨terminalInside.1.trans stays.1,stays.2.trans terminalInside.2⟩⟩

/-- When two rays connect nested tunnels in opposite order and have
opposite initial phases, their labels coincide. -/
theorem ray_label_eq_of_reversed_nested_tunnels
    {n : Nat} {first : Bool} {word : Fin n → Junction} (layout : TunnelWallOrder first word)
    {entry departure : Fin n} (entryRay : (word entry).switchWalls = true)
    (departureRay : (word departure).switchWalls = true)
    (phase : tunnelPhase first word entry.succ = tunnelPhase first word departure.castSucc)
    (inner : InsideTunnel (wallInterval layout.wallRank entry.succ)
      (wallInterval layout.wallRank departure.castSucc))
    (outer : InsideTunnel (wallInterval layout.wallRank entry.castSucc)
      (wallInterval layout.wallRank departure.succ)) :
    word entry = word departure := by
  have entryStep := layout.step entry
  have departureStep := layout.step departure
  rw [tunnelPhase_succ,entryRay,Bool.xor_true] at phase
  generalize tunnelPhase first word entry.castSucc = p at entryStep phase
  generalize tunnelPhase first word departure.castSucc = q at departureStep phase
  generalize word entry = a at entryStep entryRay ⊢
  generalize word departure = b at departureStep departureRay ⊢
  have orderedLeft := layout.ordered entry.castSucc
  have orderedRight := layout.ordered entry.succ
  cases a <;> cases b <;> cases p <;> cases q <;>
    simp_all only [Junction.switchWalls,TunnelStep,Bool.not_false,Bool.not_true,
      Bool.true_eq_false,Bool.false_eq_true,ite_true,ite_false,InsideTunnel,BelowTunnel,wallInterval] <;>
    omega

end MapFolding.JunctionInterval
