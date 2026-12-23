import MapFolding.TerminalReturnBlock

/-! A ray excursion that enters and leaves the same host can be contracted
at its two exterior columns, including when those columns straddle the host. -/

namespace MapFolding.JunctionInterval

open RayMatching TunnelWallOrder StackAssembly

private theorem exterior_return_order
    {n : Nat} {first : Bool} {word : Fin n → Junction} (layout : TunnelWallOrder first word)
    {entry exit : Fin n} {host : Fin (n+1)}
    (different : entry ≠ exit) (page : entry.val%2 = exit.val%2)
    (entryRay : (word entry).switchWalls = true) (exitRay : (word exit).switchWalls = true)
    (before : BelowTunnel (wallInterval layout.wallRank entry.castSucc) (wallInterval layout.wallRank host) ∨
      BelowTunnel (wallInterval layout.wallRank host) (wallInterval layout.wallRank entry.castSucc))
    (after : BelowTunnel (wallInterval layout.wallRank exit.succ) (wallInterval layout.wallRank host) ∨
      BelowTunnel (wallInterval layout.wallRank host) (wallInterval layout.wallRank exit.succ))
    (starts : InsideTunnel (wallInterval layout.wallRank entry.succ) (wallInterval layout.wallRank host))
    (ends : InsideTunnel (wallInterval layout.wallRank exit.castSucc) (wallInterval layout.wallRank host))
    (insideOrder : BelowTunnel (wallInterval layout.wallRank entry.succ)
        (wallInterval layout.wallRank exit.castSucc) ∨
      BelowTunnel (wallInterval layout.wallRank exit.castSucc) (wallInterval layout.wallRank entry.succ)) :
    let L := wallInterval layout.wallRank entry.castSucc
    let P := wallInterval layout.wallRank entry.succ
    let Q := wallInterval layout.wallRank exit.castSucc
    let R := wallInterval layout.wallRank exit.succ
    let H := wallInterval layout.wallRank host
    (BelowTunnel L H ∧ BelowTunnel H R ∧ BelowTunnel P Q ∧ BelowTunnel L R) ∨
    (BelowTunnel H L ∧ BelowTunnel R H ∧ BelowTunnel Q P ∧ BelowTunnel R L) ∨
    (((BelowTunnel L H ∧ BelowTunnel R H) ∨ (BelowTunnel H L ∧ BelowTunnel H R)) ∧
      ((BelowTunnel P Q ∧ BelowTunnel R L) ∨ (BelowTunnel Q P ∧ BelowTunnel L R))) := by
  have linksLow := layout.same_side_link_between different page false false
  have linksHigh := layout.same_side_link_between different page true true
  simp only [link,entryRay,exitRay,Bool.false_xor,Bool.xor_self] at linksLow linksHigh
  have widthL := layout.ordered entry.castSucc
  have widthP := layout.ordered entry.succ
  have widthQ := layout.ordered exit.castSucc
  have widthR := layout.ordered exit.succ
  have widthH := layout.ordered host
  have unequal (a : Bool) :
      (layout.wallRank (a,entry.castSucc)).val ≠ (layout.wallRank (!a,exit.succ)).val := by
    intro same
    have sides := congrArg Prod.fst (layout.distinct (Fin.ext same))
    cases a <;> contradiction
  have unequalLow := unequal false
  have unequalHigh := unequal true
  dsimp only
  rcases before with entryLow | entryHigh <;> rcases after with exitLow | exitHigh <;>
    rcases insideOrder with innerLow | innerHigh <;>
    simp only [InsideTunnel,BelowTunnel,BetweenWalls,wallInterval,Fin.lt_def,
      Bool.not_false,Bool.not_true] at * <;> omega

/-- Opposite walls of the excursion endpoints can be joined by a ray
whose balance equals that of the entire excursion. At least one boundary
ray has the new label. -/
theorem ray_step_of_exterior_return
    {n : Nat} {first : Bool} {word : Fin n → Junction} (layout : TunnelWallOrder first word)
    {entry exit : Fin n} {host : Fin (n+1)} {entryRay exitRay middleRay : Ray}
    (different : entry ≠ exit) (page : entry.val%2 = exit.val%2)
    (entryKind : word entry = entryRay.junction) (exitKind : word exit = exitRay.junction)
    (phase : tunnelPhase first word entry.castSucc = tunnelPhase first word exit.castSucc)
    (before : BelowTunnel (wallInterval layout.wallRank entry.castSucc) (wallInterval layout.wallRank host) ∨
      BelowTunnel (wallInterval layout.wallRank host) (wallInterval layout.wallRank entry.castSucc))
    (after : BelowTunnel (wallInterval layout.wallRank exit.succ) (wallInterval layout.wallRank host) ∨
      BelowTunnel (wallInterval layout.wallRank host) (wallInterval layout.wallRank exit.succ))
    (starts : InsideTunnel (wallInterval layout.wallRank entry.succ) (wallInterval layout.wallRank host))
    (ends : InsideTunnel (wallInterval layout.wallRank exit.castSucc) (wallInterval layout.wallRank host))
    (middle : TunnelStep middleRay.junction (tunnelPhase first word entry.succ)
      (wallInterval layout.wallRank entry.succ) (wallInterval layout.wallRank exit.castSucc)) :
    ∃ label : Ray,
      (label = entryRay ∨ label = exitRay) ∧ label.turn = entryRay.turn+middleRay.turn+exitRay.turn ∧
      TunnelStep label.junction (tunnelPhase first word entry.castSucc)
        (wallInterval layout.wallRank entry.castSucc) (wallInterval layout.wallRank exit.succ) := by
  have entryMark : (word entry).switchWalls = true := by rw [entryKind]; cases entryRay <;> rfl
  have exitMark : (word exit).switchWalls = true := by rw [exitKind]; cases exitRay <;> rfl
  have apart : BelowTunnel (wallInterval layout.wallRank entry.succ) (wallInterval layout.wallRank exit.castSucc) ∨
      BelowTunnel (wallInterval layout.wallRank exit.castSucc) (wallInterval layout.wallRank entry.succ) := by
    generalize tunnelPhase first word entry.succ = face at middle
    cases middleRay <;> cases face <;> first | exact Or.inl middle | exact Or.inr middle
  have geometry := exterior_return_order layout different page entryMark exitMark before after starts ends apart
  have eStep := layout.step entry
  have xStep := layout.step exit
  rw [entryKind] at eStep
  rw [exitKind,← phase] at xStep
  rw [tunnelPhase_succ,entryMark,Bool.xor_true] at middle
  have wl := layout.ordered entry.castSucc
  have wp := layout.ordered entry.succ
  have wq := layout.ordered exit.castSucc
  have wr := layout.ordered exit.succ
  have wh := layout.ordered host
  cases p : tunnelPhase first word entry.castSucc <;>
    cases entryRay <;> cases middleRay <;> cases exitRay <;>
    simp only [Ray.junction,Ray.turn,TunnelStep,p,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,reduceCtorEq,↓reduceIte] at eStep middle xStep ⊢ <;>
    first
    | exact ⟨.north,by simp,by decide,by
        simp only [Ray.junction,p,↓reduceIte,reduceCtorEq,InsideTunnel,BelowTunnel,wallInterval,Fin.lt_def] at *
        omega⟩
    | exact ⟨.south,by simp,by decide,by
        simp only [Ray.junction,p,↓reduceIte,reduceCtorEq,InsideTunnel,BelowTunnel,wallInterval,Fin.lt_def] at *
        omega⟩
    | exfalso
      simp only [InsideTunnel,BelowTunnel,wallInterval,Fin.lt_def] at *
      omega

/-- A ray excursion whose projected ends share a host contracts to one ray.
Its whole balance is preserved, and the other rays form a balanced block
on one side of the retained boundary label. -/
theorem ray_block_step_of_exterior_return
    {n : Nat} {first : Bool} {word : Fin n → Junction} {outerRays block : List Ray}
    (outer : JunctionInterval n outerRays.length) (middle : JunctionInterval n block.length)
    (layout : TunnelWallOrder first word)
    (outerReads : ∀ j, word (outer.junction j) = (outerRays.get j).junction)
    (middleReads : ∀ j, word (middle.junction j) = (block.get j).junction)
    {entry exit : Fin n} {entryRay exitRay : Ray}
    (entryAt : middle.start = entry.val+1) (exitAt : middle.start+block.length = exit.val)
    (entryPage : (outer.start+outerRays.length)%2 = entry.val%2)
    (exitPage : (outer.start+outerRays.length)%2 = exit.val%2)
    (entryKind : word entry = entryRay.junction) (exitKind : word exit = exitRay.junction)
    (startPhase : tunnelPhase first word (middle.gap 0) =
      tunnelPhase first word (outer.gap (Fin.last outerRays.length)))
    (route : outer.RayProjection middle layout)
    (start : route.host 0 = Fin.last outerRays.length)
    (finish : route.host (Fin.last block.length) = Fin.last outerRays.length)
    (before : BelowTunnel (wallInterval layout.wallRank entry.castSucc)
        (wallInterval layout.wallRank (outer.gap (Fin.last outerRays.length))) ∨
      BelowTunnel (wallInterval layout.wallRank (outer.gap (Fin.last outerRays.length)))
        (wallInterval layout.wallRank entry.castSucc))
    (after : BelowTunnel (wallInterval layout.wallRank exit.succ)
        (wallInterval layout.wallRank (outer.gap (Fin.last outerRays.length))) ∨
      BelowTunnel (wallInterval layout.wallRank (outer.gap (Fin.last outerRays.length)))
        (wallInterval layout.wallRank exit.succ)) :
    ∃ label : Ray,
      (entryRay = label ∧ balance (block ++ [exitRay]) = 0 ∨
        exitRay = label ∧ balance (entryRay :: block) = 0) ∧
      TunnelStep label.junction (tunnelPhase first word entry.castSucc)
        (wallInterval layout.wallRank entry.castSucc) (wallInterval layout.wallRank exit.succ) := by
  let host := outer.gap (Fin.last outerRays.length)
  have exterior {p : Fin (n+1)}
      (apart : BelowTunnel (wallInterval layout.wallRank p) (wallInterval layout.wallRank host) ∨
        BelowTunnel (wallInterval layout.wallRank host) (wallInterval layout.wallRank p)) (a : Bool) :
      (layout.wallRank (a,p)).val < (wallInterval layout.wallRank host).1 ∨
        (wallInterval layout.wallRank host).2 < (layout.wallRank (a,p)).val := by
    have width := layout.ordered p
    cases a <;> rcases apart with lo | hi <;>
      simp only [BelowTunnel,wallInterval,Fin.lt_def] at * <;> omega
  obtain ⟨apart,weight⟩ := terminal_return_block_endpoints outer middle layout outerReads middleReads
    entryAt exitAt entryPage exitPage startPhase route start finish (exterior before) (exterior after)
  have startAt : middle.gap 0 = entry.succ := Fin.ext entryAt
  have endAt : middle.gap (Fin.last block.length) = exit.castSucc := Fin.ext exitAt
  have middleStep : ∃ ray : Ray, balance block = ray.turn ∧
      TunnelStep ray.junction (tunnelPhase first word entry.succ)
        (wallInterval layout.wallRank entry.succ) (wallInterval layout.wallRank exit.castSucc) := by
    rw [startAt,endAt] at weight apart
    rcases apart with rises | falls
    · rw [decide_eq_true rises] at weight
      cases phase : tunnelPhase first word entry.succ
      · exact ⟨.north,by simpa only [phase,Bool.false_xor,ite_true,Ray.turn] using weight,rises⟩
      · exact ⟨.south,by simpa only [phase,Bool.xor_self,Bool.false_eq_true,ite_false,Ray.turn] using weight,rises⟩
    · have notRises : ¬ BelowTunnel (wallInterval layout.wallRank entry.succ)
          (wallInterval layout.wallRank exit.castSucc) := by
        have low := layout.ordered entry.succ
        have high := layout.ordered exit.castSucc
        simp only [BelowTunnel,wallInterval,Fin.lt_def] at *
        omega
      rw [decide_eq_false notRises] at weight
      cases phase : tunnelPhase first word entry.succ
      · exact ⟨.south,by simpa only [phase,Bool.xor_false,Bool.false_eq_true,ite_false,Ray.turn] using weight,falls⟩
      · exact ⟨.north,by simpa only [phase,Bool.xor_false,ite_true,Ray.turn] using weight,falls⟩
  obtain ⟨ray,balanceRay,step⟩ := middleStep
  have entryMark : (word entry).switchWalls = true := by rw [entryKind]; cases entryRay <;> rfl
  have rays (j : Fin block.length) : (word (middle.junction j)).switchWalls = true := by
    rw [middleReads]
    cases block.get j <;> rfl
  have phase : tunnelPhase first word entry.castSucc = tunnelPhase first word exit.castSucc := by
    have odd : block.length%2 = 1 := by omega
    rw [← endAt,RayProjection.phase_along_ray_run middle rays,startAt,tunnelPhase_succ,entryMark]
    simp only [Fin.val_last,odd,decide_true,Bool.xor_true,Bool.not_not]
  have starts := by simpa only [ContainsGap,start,startAt] using route.contains 0
  have ends := by simpa only [ContainsGap,finish,endAt] using route.contains (Fin.last block.length)
  have different : entry ≠ exit := Fin.ne_of_lt (by change entry.val < exit.val; omega)
  obtain ⟨label,kept,balanceLabel,labelStep⟩ :=
    ray_step_of_exterior_return layout different (entryPage.symm.trans exitPage) entryKind exitKind phase
      before after starts ends step
  refine ⟨label,?_,labelStep⟩
  rw [← balanceRay] at balanceLabel
  rw [balance_append]
  rcases kept with rfl | rfl
  · exact Or.inl ⟨rfl,by simpa only [balance,List.length_singleton,Int.add_zero] using
      (show balance block + exitRay.turn = 0 by omega)⟩
  · exact Or.inr ⟨rfl,by simp only [balance]; omega⟩

end MapFolding.JunctionInterval
