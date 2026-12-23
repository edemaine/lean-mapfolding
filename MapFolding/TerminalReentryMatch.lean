import MapFolding.ExteriorCrossingRuns

/-! Recover the ray match when a terminal re-entry traverses the descent. -/

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching TunnelWallOrder RayProjection StackAssembly

theorem UnmarkedAscentExteriorData.phase_at_terminal_cut_on_ascent_page {w : List Junction}
    (d : UnmarkedAscentExteriorData w) {anchor : Fin w.length}
    (inTerminal : d.terminal.start ≤ anchor.val) (page : anchor.val%2 = d.pos.v.val%2) :
    tunnelPhase d.first w.get anchor.castSucc = tunnelPhase d.first w.get d.pos.v.succ := by
  let i : Fin (d.ending.length+1) := ⟨anchor.val-d.terminal.start,by
    have fit := anchor.isLt
    have endAt := d.terminal_finishes_word
    omega⟩
  have atAnchor : d.terminal.gap i = anchor.castSucc := Fin.ext (by
    change d.terminal.start+(anchor.val-d.terminal.start) = anchor.val
    omega)
  have terminalStarts : d.terminal.gap 0 = d.finalEast.succ := Fin.ext d.terminalStart
  have descentEnds : d.pos.d.gap (Fin.last (d.before ++ [d.last]).length) = d.finalEast.castSucc :=
    Fin.ext d.outerEnd
  have descentStarts : d.pos.d.gap 0 = d.pos.v.succ := Fin.ext d.pos.dBeg
  have terminalRays (j : Fin d.ending.length) :
      (w.get (d.terminal.junction j)).switchWalls = true := by
    rw [d.terminalReads]
    cases d.ending.get j <;> rfl
  have descentRays (j : Fin (d.before ++ [d.last]).length) :
      (w.get (d.pos.d.junction j)).switchWalls = true := by
    rw [d.pos.readD]
    cases (d.before ++ [d.last]).get j <;> rfl
  have turn : (w.get d.finalEast).switchWalls = false := by rw [d.finalKind]; rfl
  rw [← atAnchor,phase_along_ray_run d.terminal terminalRays i,terminalStarts,tunnelPhase_succ,turn,Bool.xor_false,
    ← descentEnds,phase_along_ray_run d.pos.d descentRays,descentStarts,Fin.val_last]
  have same : i.val%2 = (d.before ++ [d.last]).length%2 := by
    have := d.pos.dBeg
    have := d.outerEnd
    have := d.terminalStart
    change (anchor.val-d.terminal.start)%2 = (d.before ++ [d.last]).length%2
    omega
  simp only [same,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]


/-- The intervening terminal rays, read back from the later cut. -/
def UnmarkedAscentExteriorData.backwardTerminalSlice {w : List Junction}
    (d : UnmarkedAscentExteriorData w) (anchor reentry : Fin w.length) : List Ray :=
  ((d.ending.take (anchor.val-d.terminal.start)).drop (reentry.val+1-d.terminal.start)).reverse

theorem UnmarkedAscentExteriorData.backwardTerminalSlice_length {w : List Junction}
    (d : UnmarkedAscentExteriorData w) {anchor reentry : Fin w.length}
    (later : d.terminal.junction d.departure.edge < reentry) (before : reentry < anchor) :
    (d.backwardTerminalSlice anchor reentry).length = anchor.val-reentry.val-1 := by
  unfold backwardTerminalSlice
  have depAt : (d.terminal.junction d.departure.edge).val = d.terminal.start+d.departure.edge.val := rfl
  have past : d.terminal.start ≤ reentry.val := (Nat.le_add_right _ _).trans later.le
  have order : reentry.val < anchor.val := before
  have terminalBound := d.terminal_finishes_word
  have fit : anchor.val-d.terminal.start ≤ d.ending.length := by have := anchor.isLt; omega
  simp only [List.length_reverse,List.length_drop,List.length_take_of_le fit]
  omega

theorem UnmarkedAscentExteriorData.backwardTerminalSlice_reads {w : List Junction}
    (d : UnmarkedAscentExteriorData w) {anchor reentry : Fin w.length}
    (later : d.terminal.junction d.departure.edge < reentry) (before : reentry < anchor)
    (middle : JunctionInterval w.length (d.backwardTerminalSlice anchor reentry).length)
    (starts : middle.start = anchor.rev.val+1) (i : Fin (d.backwardTerminalSlice anchor reentry).length) :
    (w.get (middle.junction i).rev).reverseTurn =
      ((d.backwardTerminalSlice anchor reentry).get i).junction := by
  let slice := d.backwardTerminalSlice anchor reentry
  have len := d.backwardTerminalSlice_length later before
  have past : d.terminal.start ≤ reentry.val := (Nat.le_add_right _ _).trans later.le
  have order : reentry.val < anchor.val := before
  have terminalBound := d.terminal_finishes_word
  have fit : anchor.val-d.terminal.start ≤ d.ending.length := by have := anchor.isLt; omega
  have iFits := i.isLt
  have anchorFits := anchor.isLt
  let j : Fin d.ending.length := ⟨anchor.val-1-i.val-d.terminal.start,by omega⟩
  have atJ : (middle.junction i).rev = d.terminal.junction j := Fin.ext (by
    change (middle.junction i).rev.val = d.terminal.start+(anchor.val-1-i.val-d.terminal.start)
    simp only [Fin.val_rev,JunctionInterval.junction,starts]
    omega)
  change (w.get (middle.junction i).rev).reverseTurn = (slice.get i).junction
  rw [atJ,d.terminalReads]
  have letters : slice.get i = d.ending.get j := by
    have atIndex : i.val < ((d.ending.take (anchor.val-d.terminal.start)).drop
        (reentry.val+1-d.terminal.start)).reverse.length := i.isLt
    change ((d.ending.take (anchor.val-d.terminal.start)).drop
      (reentry.val+1-d.terminal.start)).reverse[i.val]'atIndex = d.ending[j.val]'j.isLt
    simp only [List.getElem_reverse,List.getElem_drop,List.getElem_take,
      List.length_drop,List.length_take_of_le fit,j]
    congr 1
    omega
  rw [letters]
  cases d.ending.get j <;> rfl

/-- The reverse terminal slice consists of exactly the cut's intervening
junctions, with their forward order restored. -/
theorem UnmarkedAscentExteriorData.backwardTerminalSlice_word {w : List Junction}
    (d : UnmarkedAscentExteriorData w) {anchor reentry : Fin w.length}
    (later : d.terminal.junction d.departure.edge < reentry) (before : reentry < anchor) :
    valleyLabels (d.backwardTerminalSlice anchor reentry).reverse =
      (w.take anchor.val).drop (reentry.val+1) := by
  have lower : d.terminal.start ≤ reentry.val := (Nat.le_add_right _ _).trans later.le
  have order : reentry.val < anchor.val := before
  have bound := anchor.isLt
  have finished := d.terminal_finishes_word
  have fit : anchor.val-d.terminal.start ≤ d.ending.length := by omega
  let slice := (d.ending.take (anchor.val-d.terminal.start)).drop (reentry.val+1-d.terminal.start)
  change valleyLabels slice.reverse.reverse = _
  rw [List.reverse_reverse]
  have len : slice.length = anchor.val-reentry.val-1 := by
    simpa only [backwardTerminalSlice,List.length_reverse] using d.backwardTerminalSlice_length later before
  apply List.ext_getElem
  · simp only [valleyLabels,List.length_map,len,List.length_drop,List.length_take_of_le bound.le]
    omega
  · intro i hi hj
    let k : Fin d.ending.length := ⟨reentry.val+1-d.terminal.start+i,by
      simp only [valleyLabels,List.length_map,len] at hi
      omega⟩
    have atWord : (d.terminal.junction k).val = reentry.val+1+i := by
      change d.terminal.start+(reentry.val+1-d.terminal.start+i) = _
      omega
    have read := d.terminalReads k
    simp only [valleyLabels,List.getElem_map,slice,List.getElem_drop,List.getElem_take]
    simp only [List.get_eq_getElem,atWord] at read
    simpa only [k,Ray.junction] using read.symm

/-- When a backward terminal projection traverses the entire earlier
descent and exits its far tunnel, the terminal slice matches the
descent with zero balance at both ends. -/
theorem UnmarkedAscentExteriorData.match_of_far_descent_reentry
    {w : List Junction} (d : UnmarkedAscentExteriorData w) {anchor reentry : Fin w.length}
    (later : d.terminal.junction d.departure.edge < reentry) (before : reentry < anchor)
    (page : anchor.val%2 = d.pos.v.val%2)
    (outside : ¬ InsideTunnel (wallInterval d.layout.wallRank anchor.succ)
      (wallInterval d.layout.wallRank d.pos.v.castSucc))
    (reentryPage : reentry.val%2 = d.finalEast.val%2)
    (reentryOutside : ¬ InsideTunnel (wallInterval d.layout.wallRank reentry.castSucc)
      (wallInterval d.layout.wallRank d.finalEast.castSucc))
    (middle : JunctionInterval w.length (anchor.val-reentry.val-1))
    (starts : middle.start = anchor.rev.val+1)
    (route : (reverseRayRun (d.before ++ [d.last]) d.pos.d).RayProjection middle d.layout.reverse)
    (start : route.host 0 = Fin.last (d.before ++ [d.last]).reverse.length)
    (finish : route.host (Fin.last (anchor.val-reentry.val-1)) = 0) :
    Arrangable 0 0 (d.before ++ [d.last]) (d.backwardTerminalSlice anchor reentry) := by
  let right := d.before ++ [d.last]
  let outer := reverseRayRun right d.pos.d
  let slice := d.backwardTerminalSlice anchor reentry
  let reversed := fun j : Fin w.length => (w.get j.rev).reverseTurn
  let backFirst := tunnelPhase d.first w.get (Fin.last w.length)
  have past : d.terminal.start ≤ reentry.val := (Nat.le_add_right _ _).trans later.le
  have len : slice.length = anchor.val-reentry.val-1 := d.backwardTerminalSlice_length later before
  let clipped : JunctionInterval w.length slice.length := ⟨middle.start,by rw [len]; exact middle.fits⟩
  let projected : outer.RayProjection (clipped.takePrefix slice.length le_rfl) d.layout.reverse :=
    route.reindex rfl len.symm rfl rfl
  have sameHost (i : Fin (slice.length+1)) :
      (projected.host i).val = (route.host (i.cast (congrArg (·+1) len))).val :=
    route.reindex_host_val rfl len.symm rfl rfl i
  have sameStart : projected.host 0 = Fin.last right.reverse.length :=
    Fin.ext (by rw [sameHost,Fin.cast_zero,start])
  have sameFinish : projected.host (Fin.last slice.length) = 0 :=
    Fin.ext (by rw [sameHost,Fin.cast_last,finish])
  have readOuter (i : Fin right.reverse.length) :
      reversed (outer.junction i) = (right.reverse.get i).junction :=
    reverseRayRun_read right d.pos.d d.pos.readD i
  have readSlice (i : Fin slice.length) : reversed (clipped.junction i) = (slice.get i).junction :=
    d.backwardTerminalSlice_reads later before clipped starts i
  have initial : clipped.gap 0 = anchor.rev.succ := Fin.ext starts
  have outerEnd : outer.start+right.reverse.length = d.pos.v.rev.val := by
    have fits : d.pos.d.start+right.length ≤ w.length := d.pos.d.fits
    have beginAt := d.pos.dBeg
    have eastFits := d.pos.v.isLt
    change w.length-(d.pos.d.start+right.length)+right.reverse.length = _
    simp only [List.length_reverse,Fin.val_rev]
    change d.pos.d.start = d.pos.v.val+1 at beginAt
    omega
  have hostEnd : outer.gap (Fin.last right.reverse.length) = d.pos.v.rev.castSucc := Fin.ext outerEnd
  have side : clipped.start%2 = (outer.start+right.reverse.length+1)%2 := by
    change middle.start%2 = _
    rw [starts,outerEnd]
    have anchorFits := anchor.isLt
    have eastFits := d.pos.v.isLt
    simp only [Fin.val_rev]
    omega
  have phase : tunnelPhase backFirst reversed (clipped.gap 0) =
      tunnelPhase backFirst reversed (outer.gap (Fin.last right.reverse.length)) := by
    rw [initial,hostEnd]
    change tunnelPhase (tunnelPhase d.first w.get (Fin.last w.length))
        (fun j => (w.get j.rev).reverseTurn) anchor.rev.succ =
      tunnelPhase (tunnelPhase d.first w.get (Fin.last w.length))
        (fun j => (w.get j.rev).reverseTurn) d.pos.v.rev.castSucc
    rw [phase_reverse,phase_reverse,Fin.rev_succ,Fin.rev_castSucc,Fin.rev_rev,Fin.rev_rev]
    exact d.phase_at_terminal_cut_on_ascent_page (past.trans before.le) page
  have otherColumn : anchor.succ ≠ d.pos.v.succ := by
    intro same
    have vals := congrArg Fin.val same
    have := d.pos.dBeg
    have := d.outerEnd
    have := d.terminalStart
    change anchor.val+1 = d.pos.v.val+1 at vals
    omega
  have outsideNear : ¬ InsideTunnel (wallInterval d.layout.wallRank anchor.succ)
      (wallInterval d.layout.wallRank d.pos.v.succ) := by
    intro inside
    have step := d.layout.step d.pos.v
    rw [d.pos.vKind] at step
    exact outside ⟨step.1.trans inside.1,inside.2.trans step.2⟩
  have away := d.layout.wall_outside_of_disjoint_or_enclosing
    ((d.layout.laminar otherColumn).imp id (Or.imp id fun h => h.resolve_left outsideNear))
  have exposed : projected.StartWallExposedAt (Fin.last right.reverse.length) := by
    intro j odd left rightStay b
    apply start_wall_clear_of_external_entry (clipped.takePrefix slice.length le_rfl) d.layout.reverse starts
      (outer.gap (Fin.last right.reverse.length)) j odd
        (left ▸ projected.contains j.castSucc) (rightStay ▸ projected.contains j.succ) _ b
    rw [hostEnd]
    change (d.layout.wallRank ((reversed anchor.rev).switchWalls,anchor.rev.castSucc.rev)).val <
        (wallInterval d.layout.wallRank d.pos.v.rev.castSucc.rev).1 ∨
      (wallInterval d.layout.wallRank d.pos.v.rev.castSucc.rev).2 <
        (d.layout.wallRank ((reversed anchor.rev).switchWalls,anchor.rev.castSucc.rev)).val
    simpa only [Fin.rev_castSucc,Fin.rev_rev,wallInterval] using away ((reversed anchor.rev).switchWalls)
  obtain ⟨placement,_,labels,levels⟩ :=
    projected.backward_prefix_match readOuter readSlice side phase sameStart sameFinish exposed
  have exitAt : clipped.start+slice.length = reentry.rev.val := by
    have := anchor.isLt
    have := reentry.isLt
    have ordered : reentry.val < anchor.val := before
    change middle.start+slice.length = _
    rw [starts,len]
    simp only [Fin.val_rev]
    omega
  have farStart : outer.start = d.finalEast.rev.val+1 := by
    have farFits := d.finalEast.isLt
    have fits := d.pos.d.fits
    change w.length-(d.pos.d.start+right.length) = _
    rw [d.outerEnd]
    simp only [Fin.val_rev]
    omega
  have openPage : outer.start%2 ≠ reentry.rev.val%2 := by
    have := reentry.isLt
    have := d.finalEast.isLt
    rw [farStart]
    simp only [Fin.val_rev]
    omega
  have parity : slice.length%2 = right.reverse.length%2 := by omega
  have farHost : outer.gap 0 = d.finalEast.rev.succ := Fin.ext (by simp only [gap,Fin.val_zero,Nat.add_zero,
    Fin.val_succ,farStart])
  have different : reentry.castSucc ≠ d.finalEast.castSucc := by
    intro eq
    have same := congrArg Fin.val eq
    have terminal := d.terminalStart
    simp only [Fin.val_castSucc] at same
    omega
  have exitAway := d.layout.wall_outside_of_disjoint_or_enclosing
    ((d.layout.laminar different).imp id (Or.imp id fun h => h.resolve_left reentryOutside))
  have exitWalls (a : Bool) :
      (d.layout.reverse.wallRank (a,reentry.rev.succ)).val ≤
        (wallInterval d.layout.reverse.wallRank (outer.gap 0)).1 ∨
      (wallInterval d.layout.reverse.wallRank (outer.gap 0)).2 ≤
        (d.layout.reverse.wallRank (a,reentry.rev.succ)).val := by
    simpa only [farHost,reverse,Fin.rev_succ,Fin.rev_rev,wallInterval] using (exitAway a).imp (·.le) (·.le)
  have weight := balance_of_backward_projection outer (clipped.takePrefix slice.length le_rfl)
    d.layout.reverse readOuter readSlice (by simp [right]) side phase parity projected sameStart sameFinish exposed
    (projected.flattened_finish_free_at_backward_exit exitAt openPage exitWalls sameFinish)
  have fit := arrangable_of_equal_prefix_balances placement labels levels
  simpa only [weight,List.reverse_reverse,balance_reverse,sub_self] using fit

end MapFolding.GluingCandidate
