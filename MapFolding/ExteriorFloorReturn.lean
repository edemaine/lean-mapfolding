import MapFolding.ExteriorTerminalProjection
import MapFolding.TerminalReturnIndexed
import MapFolding.ShortcutOrderTransport

/-! Contract a return occurring entirely within the exterior floor. -/

namespace MapFolding.GluingCandidate

open JunctionInterval TunnelWallOrder RayMatching StackAssembly RayProjection

/-- An exterior floor returning through an opposite ray can be shortened
using the balance of the intervening floor rays, unless a retained link
crosses the new ray. -/
theorem exterior_floor_return_shortens_or_has_crossing_ray
    {w : List Junction} {first : Bool} {floorPrefix ending : List Ray}
    {layout : TunnelWallOrder first w.get} {entry : Fin w.length}
    {terminal : JunctionInterval w.length ending.length} {edge : Fin ending.length}
    (intervals : TerminalExteriorIntervals (word := w.get) entry terminal edge floorPrefix)
    (aligned : TerminalDepartureAlignment layout entry (terminal.junction edge))
    (entryRay : (w.get entry).switchWalls = true)
    (departureRay : (w.get (terminal.junction edge)).switchWalls = true)
    (j : Fin intervals.priorRays.reverse.length)
    (route : (reverseRayRun intervals.tailRays intervals.tail).RayProjection
      ((reverseRayRun intervals.priorRays intervals.prior).takePrefix j.val j.isLt.le) layout.reverse)
    (start : route.host 0 = Fin.last intervals.tailRays.reverse.length)
    (finish : route.host (Fin.last j.val) = Fin.last intervals.tailRays.reverse.length)
    (page : ((reverseRayRun intervals.priorRays intervals.prior).junction j).rev.val%2 =
      (terminal.junction edge).val%2)
    (inner : InsideTunnel
      (wallInterval layout.wallRank ((reverseRayRun intervals.priorRays intervals.prior).junction j).rev.castSucc)
      (wallInterval layout.wallRank (terminal.junction edge).castSucc)) :
    let cut := ((reverseRayRun intervals.priorRays intervals.prior).junction j).rev
    ∃ r : Ray, balance (intervals.priorRays.reverse.take j.val) = r.turn ∧
      ((let reduced := w.take cut.val ++ r.junction :: w.drop (entry.val+1)
        reduced.length < w.length ∧
          ∃ newFirst : Bool, ∃ shorter : TunnelWallOrder newFirst reduced.get,
            ∃ col : Fin (reduced.length+1) → Fin (w.length+1),
              (∀ p, (col p).val = if p.val ≤ cut.val then p.val else p.val + (entry.val-cut.val)) ∧
              ∀ a b, shorter.wallRank a < shorter.wallRank b ↔
                layout.wallRank (a.1,col a.2) < layout.wallRank (b.1,col b.2)) ∨
        ∃ k : Fin w.length, (k < cut ∨ entry < k) ∧ k.val%2 = entry.val%2 ∧
          layout.JoinsTunnelInteriors k (terminal.junction edge) ∧
          ∃ a b, let e := link w.get k a
            Alternates (layout.wallRank e.1).val (layout.wallRank e.2).val
              (layout.wallRank (b,cut.castSucc)).val (layout.wallRank (!b,entry.succ)).val) := by
  let ex := (reverseRayRun intervals.priorRays intervals.prior).junction j
  let cut := ex.rev
  let border := terminal.junction edge
  let word := fun k : Fin w.length => (w.get k.rev).reverseTurn
  let prior := reverseRayRun intervals.priorRays intervals.prior
  let outer := reverseRayRun intervals.tailRays intervals.tail
  let block := intervals.priorRays.reverse.take j.val
  have len : block.length = j.val := List.length_take_of_le j.isLt.le
  let middle : JunctionInterval w.length block.length := ⟨prior.start,by
    rw [len]
    exact (Nat.add_le_add_left j.isLt.le _).trans prior.fits⟩
  let innerRoute : outer.RayProjection middle layout.reverse := route.reindex rfl len.symm rfl rfl
  have innerHost (i : Fin (block.length+1)) :
      (innerRoute.host i).val = (route.host (i.cast (congrArg (·+1) len))).val :=
    route.reindex_host_val rfl len.symm rfl rfl i
  have innerStart : innerRoute.host 0 = Fin.last intervals.tailRays.reverse.length := Fin.ext (by
    rw [innerHost,Fin.cast_zero,start])
  have innerFinish : innerRoute.host (Fin.last block.length) = Fin.last intervals.tailRays.reverse.length := Fin.ext (by
    rw [innerHost,Fin.cast_last,finish])
  have outerReads (i : Fin intervals.tailRays.reverse.length) :
      word (outer.junction i) = (intervals.tailRays.reverse.get i).junction :=
    reverseRayRun_read intervals.tailRays intervals.tail intervals.tailReads i
  have middleReads (i : Fin block.length) :
      word (middle.junction i) = (block.get i).junction := by
    let atPrior : Fin intervals.priorRays.reverse.length := i.castLE (len.trans_le j.isLt.le)
    rw [show middle.junction i = prior.junction atPrior from rfl]
    rw [show word (prior.junction atPrior) = _ from reverseRayRun_read _ _ intervals.priorReads atPrior]
    exact congrArg Ray.junction List.getElem_take.symm
  obtain ⟨outerEnd,entryAt,entryPage,before,phase⟩ := reversed_tail_boundary intervals.tail intervals.prior layout
    intervals.tailAt intervals.priorAt entryRay departureRay aligned.page aligned.inner aligned.innerPhase
  have exitAt : middle.start + block.length = ex.val := by
    change prior.start+block.length = prior.start+j.val
    rw [len]
  have exitPage : border.rev.val%2 = ex.val%2 := by
    have borderFits := border.isLt
    have cutFits := ex.isLt
    change ex.rev.val%2 = border.val%2 at page
    simp only [Fin.val_rev] at page ⊢
    omega
  have departureBack : (word border.rev).switchWalls = true := by
    simpa only [word,Fin.rev_rev,Junction.switchWalls_reverseTurn] using departureRay
  have entryBack : (word entry.rev).switchWalls = true := by
    simpa only [word,Fin.rev_rev,Junction.switchWalls_reverseTurn] using entryRay
  have exitBack : (word ex).switchWalls = true := by
    rw [show word ex = _ from reverseRayRun_read _ _ intervals.priorReads j]
    cases intervals.priorRays.reverse.get j <;> rfl
  have after : InsideTunnel (wallInterval layout.reverse.wallRank ex.succ)
      (wallInterval layout.reverse.wallRank border.rev.succ) := by
    change InsideTunnel (wallInterval layout.wallRank ex.succ.rev)
      (wallInterval layout.wallRank border.rev.succ.rev)
    simpa only [Fin.rev_succ,Fin.rev_rev] using inner
  obtain ⟨r,weight,outcome⟩ := indexed_terminal_return_shortcut_or_crossing outer middle layout.reverse
    outerReads middleReads outerEnd entryAt exitAt entryPage exitPage departureBack entryBack exitBack
    phase innerRoute innerStart innerFinish before after
  refine ⟨r,weight,?_⟩
  rcases outcome with folded | ⟨kept,retained,samePage,bridge,a,b,crosses⟩
  · have priorOrder : entry.rev < ex := by
      change prior.start = entry.rev.val+1 at entryAt
      change prior.start+block.length = ex.val at exitAt
      change entry.rev.val < ex.val
      omega
    have cutOrder : cut.val < entry.val := by
      change ex.rev < entry
      simpa only [Fin.rev_rev] using Fin.rev_lt_rev.mpr priorOrder
    have entryFits := entry.isLt
    refine Or.inl ⟨?_,?_⟩
    · change (w.take cut.val ++ r.junction :: w.drop (entry.val+1)).length < w.length
      simp only [List.length_append,List.length_cons,List.length_take,List.length_drop]
      omega
    · dsimp only at folded
      rw [show List.ofFn word = reverseWord w from ofFn_reversed_letters w] at folded
      obtain ⟨backOrder,backCol,backLocation,backRank⟩ := folded
      have transport := reverse_shortcut_order layout (show cut < entry from cutOrder) r.junction
        (by simp only [cut,Fin.rev_rev]) backOrder backCol
        (by simpa only [cut,Fin.rev_rev] using backLocation) backRank
      cases r <;> exact transport
  · let k := kept.rev
    have keptCut : k < cut ∨ entry < k := by
      rcases retained with beforeCut | afterCut
      · exact Or.inr (by simpa only [Fin.rev_rev] using Fin.rev_lt_rev.mpr beforeCut)
      · exact Or.inl (Fin.rev_lt_rev.mpr afterCut)
    have originalPage : k.val%2 = entry.val%2 := by
      have keptFits := kept.isLt
      have entryFits := entry.isLt
      simp only [k,Fin.val_rev] at samePage ⊢
      omega
    have originalBridge : layout.JoinsTunnelInteriors k border := by
      change (InsideTunnel (wallInterval layout.wallRank kept.castSucc.rev)
          (wallInterval layout.wallRank border.rev.castSucc.rev) ∧
        InsideTunnel (wallInterval layout.wallRank kept.succ.rev)
          (wallInterval layout.wallRank border.rev.succ.rev)) ∨
        (InsideTunnel (wallInterval layout.wallRank kept.castSucc.rev)
            (wallInterval layout.wallRank border.rev.succ.rev) ∧
          InsideTunnel (wallInterval layout.wallRank kept.succ.rev)
            (wallInterval layout.wallRank border.rev.castSucc.rev)) at bridge
      simp only [Fin.rev_castSucc,Fin.rev_succ,Fin.rev_rev] at bridge
      exact bridge.imp And.symm And.symm
    refine Or.inr ⟨k,keptCut,originalPage,originalBridge,a ^^ (w.get k).switchWalls,!b,?_⟩
    change Alternates (layout.wallRank (a,kept.castSucc.rev)).val
      (layout.wallRank (a ^^ (word kept).switchWalls,kept.succ.rev)).val
      (layout.wallRank (b,entry.rev.castSucc.rev)).val (layout.wallRank (!b,ex.succ.rev)).val at crosses
    simp only [word,Junction.switchWalls_reverseTurn,Fin.rev_castSucc,Fin.rev_succ,Fin.rev_rev] at crosses
    dsimp only
    simp only [link,Bool.xor_assoc,Bool.xor_self,Bool.xor_false,Bool.not_not]
    unfold Alternates at crosses ⊢
    rw [Nat.min_comm (layout.wallRank (a ^^ (w.get k).switchWalls,k.castSucc)).val,
      Nat.max_comm (layout.wallRank (a ^^ (w.get k).switchWalls,k.castSucc)).val,
      Nat.min_comm (layout.wallRank (!b,cut.castSucc)).val,
      Nat.max_comm (layout.wallRank (!b,cut.castSucc)).val]
    exact crosses

end MapFolding.GluingCandidate
