import MapFolding.EastTurnRetarget
import MapFolding.RetainedRayProjection
import MapFolding.TerminalReentryMatch

/-! Reattach the terminal descent to its later far entry. -/

namespace MapFolding.GluingCandidate

open JunctionInterval RayMatching TunnelWallOrder StackAssembly

/-- A shorter word obtained by deleting the earlier terminal block,
with the later departure and the surviving wall comparisons preserved. -/
def FarTerminalShortening {w : List Junction} (d : UnmarkedAscentExteriorData w)
    (reentry anchor : Fin w.length) : Prop :=
  let reduced := w.take d.finalEast.val ++ Junction.east :: w.drop (reentry.val+1)
  let ending := d.ending.drop (reentry.val+1-d.terminal.start)
  reduced.Sublist w ∧ reduced.length < w.length ∧
     ∃ layout : TunnelWallOrder d.first reduced.get,
       ∃ col : Fin (reduced.length+1) → Fin (w.length+1),
       (∀ p, (col p).val = if p.val ≤ d.finalEast.val then p.val else p.val+(reentry.val-d.finalEast.val)) ∧
       (∀ a b, layout.wallRank a < layout.wallRank b ↔
         d.layout.wallRank (a.1,col a.2) < d.layout.wallRank (b.1,col b.2)) ∧
       ∃ outer : JunctionInterval reduced.length (d.before ++ [d.last]).length,
       ∃ terminal : JunctionInterval reduced.length ending.length,
       ∃ ascent : Fin reduced.length,
         outer.start = d.pos.d.start ∧ terminal.start = d.terminal.start ∧
         ascent.val = d.pos.v.val ∧
         ∃ departure : TerminalDeparture outer terminal layout ascent,
           departure.edge.val = anchor.val-reentry.val-1

/-- The earlier terminal block can be deleted or a retained link blocks
the new turn by connecting its old inner tunnel to the exterior. -/
def FarTerminalRetargetOutcome {w : List Junction} (d : UnmarkedAscentExteriorData w)
    (reentry anchor : Fin w.length) : Prop :=
  FarTerminalShortening d reentry anchor ∨
  (∃ k : Fin w.length, (k < d.finalEast ∨ reentry < k) ∧ k.val%2 = d.finalEast.val%2 ∧
    (let t := wallInterval d.layout.wallRank
     (InsideTunnel (t k.castSucc) (t d.finalEast.succ) ∧
         ¬ InsideTunnel (t k.succ) (t d.finalEast.castSucc)) ∨
       (¬ InsideTunnel (t k.castSucc) (t d.finalEast.castSucc) ∧
         InsideTunnel (t k.succ) (t d.finalEast.succ))) ∧
    ∃ a b, let e := link w.get k a
      Alternates (d.layout.wallRank e.1).val (d.layout.wallRank e.2).val
        (d.layout.wallRank (b,d.finalEast.castSucc)).val (d.layout.wallRank (b,reentry.succ)).val)

theorem UnmarkedAscentExteriorData.retarget_far_terminal_reentry
    {w : List Junction} (d : UnmarkedAscentExteriorData w) {reentry anchor : Fin w.length}
    (later : d.terminal.junction d.departure.edge < reentry) (before : reentry < anchor)
    (reentryPage : reentry.val%2 = d.finalEast.val%2)
    (anchorPage : anchor.val%2 = d.pos.v.val%2)
    (outsideReentry : ¬ InsideTunnel (wallInterval d.layout.wallRank reentry.castSucc)
      (wallInterval d.layout.wallRank d.finalEast.castSucc))
    (outsideAnchor : ¬ InsideTunnel (wallInterval d.layout.wallRank anchor.succ)
      (wallInterval d.layout.wallRank d.pos.v.castSucc))
    (under : d.pos.d.ContainsGap d.layout (Fin.last (d.before ++ [d.last]).length) reentry.succ)
    (middle : JunctionInterval w.length (anchor.val-reentry.val-1))
    (starts : middle.start = anchor.rev.val+1)
    (route : (reverseRayRun (d.before ++ [d.last]) d.pos.d).RayProjection middle d.layout.reverse)
    (start : route.host 0 = Fin.last (d.before ++ [d.last]).reverse.length)
    (finish : route.host (Fin.last (anchor.val-reentry.val-1)) = 0)
    (matched : Arrangable 0 0 (d.before ++ [d.last]) (d.backwardTerminalSlice anchor reentry)) :
    FarTerminalRetargetOutcome d reentry anchor := by
  let east := d.finalEast
  let right := d.before ++ [d.last]
  let delta := reentry.val-east.val
  let gapLength := anchor.val-reentry.val-1
  let reduced := w.take east.val ++ Junction.east :: w.drop (reentry.val+1)
  let ending := d.ending.drop (reentry.val+1-d.terminal.start)
  have beforeDep : east.val < (d.terminal.junction d.departure.edge).val := by
    change east.val < d.terminal.start+d.departure.edge.val
    have begins := d.terminalStart
    omega
  have ordVal : east.val < reentry.val := beforeDep.trans later
  have eastAt : d.terminal.start = east.val+1 := d.terminalStart
  have terminalEnd := d.terminal_finishes_word
  have reentryFits := reentry.isLt
  have anchorFits := anchor.isLt
  have beforeVal : reentry.val < anchor.val := before
  have eastFits := east.isLt
  have reducedLength : reduced.length = w.length-delta := by
    simp only [reduced,List.length_append,List.length_cons,List.length_take_of_le eastFits.le,List.length_drop]
    dsimp only [delta]
    omega
  have shorter : reduced.length < w.length := by rw [reducedLength]; dsimp only [delta]; omega
  have endingLength : ending.length = w.length-(reentry.val+1) := by
    simp only [ending,List.length_drop]
    omega
  have ownEnd : d.pos.d.gap (Fin.last right.length) = east.castSucc := Fin.ext d.outerEnd
  have inside : InsideTunnel (wallInterval d.layout.wallRank reentry.succ)
      (wallInterval d.layout.wallRank east.castSucc) := by
    rw [← ownEnd]
    exact under
  have rays (k : Fin w.length) (after : east < k) (within : k ≤ reentry) :
      (w.get k).switchWalls = true := by
    have afterVal : east.val < k.val := after
    have kFits := k.isLt
    let j : Fin d.ending.length := ⟨k.val-d.terminal.start,by omega⟩
    have eq : k = d.terminal.junction j := Fin.ext (by
      change k.val = d.terminal.start+(k.val-d.terminal.start)
      omega)
    rw [eq,d.terminalReads]
    cases d.ending.get j <;> rfl
  obtain ⟨layout,col,positions,ranks⟩ | crossing := d.layout.east_retarget_or_crossing
    ordVal reentryPage.symm d.finalKind rays inside outsideReentry
  · have sub : reduced.Sublist w := by
      have read : reduced = w.take (east.val+1) ++ w.drop (reentry.val+1) := by
        rw [List.take_succ_eq_append_getElem eastFits,← List.get_eq_getElem,d.finalKind]
        simp only [reduced,List.append_assoc,List.singleton_append]
      have prefixSublist : (w.take (east.val+1)).Sublist (w.take (reentry.val+1)) := by
        have h := List.take_sublist (east.val+1) (w.take (reentry.val+1))
        simpa only [List.take_take,Nat.min_eq_left (Nat.succ_le_succ ordVal.le)] using h
      simpa only [read,List.take_append_drop] using
        prefixSublist.append (List.Sublist.refl (w.drop (reentry.val+1)))
    have outerEnd : d.pos.d.start+right.length = east.val := d.outerEnd
    have ascentAt := d.pos.dBeg
    let outer' : JunctionInterval reduced.length right.length := ⟨d.pos.d.start,by
      rw [outerEnd,reducedLength]
      dsimp only [delta]
      omega⟩
    let terminal' : JunctionInterval reduced.length ending.length := ⟨d.terminal.start,by
      rw [endingLength,reducedLength]
      dsimp only [delta]
      omega⟩
    let ascent' : Fin reduced.length := ⟨d.pos.v.val,by
      rw [reducedLength]
      dsimp only [delta]
      omega⟩
    let edge : Fin ending.length := ⟨gapLength,by
      rw [endingLength]
      dsimp only [gapLength]
      omega⟩
    let oldMiddle : JunctionInterval w.length gapLength := ⟨reentry.val+1,by
      dsimp only [gapLength]
      omega⟩
    have reflected : middle.start = oldMiddle.reversed.start := by
      rw [starts]
      change anchor.rev.val+1 = w.length-(reentry.val+1+gapLength)
      simp only [Fin.val_rev,gapLength]
      omega
    let backward : d.pos.d.reversed.RayProjection oldMiddle.reversed d.layout.reverse :=
      route.reindex List.length_reverse rfl rfl reflected
    let forward := backward.unreverse
    have forwardStart : forward.host 0 = Fin.last right.length := by
      apply Fin.ext
      have h := route.reindex_host_val List.length_reverse rfl rfl reflected (Fin.last gapLength)
      change (backward.host (Fin.last gapLength)).val = _ at h
      simp only [Fin.cast_refl,id_eq] at h
      rw [show route.host (Fin.last gapLength) = 0 from finish] at h
      change (backward.host (0 : Fin (gapLength+1)).rev).rev.val = _
      rw [Fin.rev_zero,Fin.val_rev,h]
      simp [right]
    have forwardFinish : forward.host (Fin.last gapLength) = 0 := by
      apply Fin.ext
      have h := route.reindex_host_val List.length_reverse rfl rfl reflected (0 : Fin (gapLength+1))
      change (backward.host 0).val = _ at h
      simp only [Fin.cast_refl,id_eq,start,Fin.val_last,List.length_reverse] at h
      change (backward.host (Fin.last gapLength).rev).rev.val = _
      rw [Fin.rev_last,Fin.val_rev,h]
      simp
    have keepOuter (p : Fin (right.length+1)) : col (outer'.gap p) = d.pos.d.gap p := by
      apply Fin.ext
      rw [positions,ite_eq_left]
      · rfl
      · have bound := p.isLt
        change d.pos.d.start+p.val ≤ east.val
        omega
    have keepMiddle (p : Fin (gapLength+1)) :
        col ((terminal'.takePrefix edge.val edge.isLt.le).gap p) = oldMiddle.gap p := by
      apply Fin.ext
      rw [positions,ite_eq_right]
      · change d.terminal.start+p.val+delta = reentry.val+1+p.val
        dsimp only [delta]
        omega
      · change ¬ d.terminal.start+p.val ≤ east.val
        omega
    have pages (i : Fin right.length) (j : Fin gapLength)
        (h : (d.pos.d.junction i).val%2 = (oldMiddle.junction j).val%2) :
        (outer'.junction i).val%2 = ((terminal'.takePrefix edge.val edge.isLt.le).junction j).val%2 := by
      change (d.pos.d.start+i.val)%2 = (reentry.val+1+j.val)%2 at h
      change (d.pos.d.start+i.val)%2 = (d.terminal.start+j.val)%2
      change reentry.val%2 = east.val%2 at reentryPage
      omega
    let carried := forward.transport col ranks keepOuter keepMiddle pages
    have labels : ending.take edge.val = (d.backwardTerminalSlice anchor reentry).reverse := by
      have split : anchor.val-d.terminal.start = (reentry.val+1-d.terminal.start)+gapLength := by
        dsimp only [gapLength]
        omega
      simp only [UnmarkedAscentExteriorData.backwardTerminalSlice,List.reverse_reverse,ending,
        List.take_drop,split,edge]
    have retainedEdge : col (terminal'.junction edge).succ = anchor.succ := by
      apply Fin.ext
      rw [positions,ite_eq_right]
      · change d.terminal.start+gapLength+1+delta = anchor.val+1
        dsimp only [gapLength,delta]
        omega
      · change ¬ d.terminal.start+gapLength+1 ≤ east.val
        omega
    have retainedAscent : col ascent'.castSucc = d.pos.v.castSucc := by
      apply Fin.ext
      rw [positions,ite_eq_left]
      · rfl
      · change d.pos.v.val ≤ east.val
        omega
    let departure : TerminalDeparture outer' terminal' layout ascent' := by
      refine ⟨edge,carried,forwardStart,forwardFinish,?_,?_,?_⟩
      · rw [labels]
        exact matched.reverse
      · change (d.terminal.start+gapLength)%2 = d.pos.v.val%2
        change reentry.val%2 = east.val%2 at reentryPage
        dsimp only [gapLength]
        omega
      · intro held
        apply outsideAnchor
        exact ⟨by simpa only [retainedEdge,retainedAscent,Fin.lt_def,wallInterval] using
                  (ranks (false,ascent'.castSucc) (false,(terminal'.junction edge).succ)).mp held.1,
               by simpa only [retainedEdge,retainedAscent,Fin.lt_def,wallInterval] using
                  (ranks (true,(terminal'.junction edge).succ) (true,ascent'.castSucc)).mp held.2⟩
    exact Or.inl ⟨sub,shorter,layout,col,positions,ranks,outer',terminal',ascent',rfl,rfl,rfl,departure,rfl⟩
  · exact Or.inr crossing

end MapFolding.GluingCandidate
